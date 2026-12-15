module

public import JSPPenrose.JangPrincipalBound
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
Global Lipschitz continuity and monotonicity of the actual normalized
graph gradient. A positive linear viscosity gives strong monotonicity.
-/

@[expose] public section

namespace JSPPenrose.Jang

noncomputable section

open Set
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem graphFlux_lipschitz : LipschitzWith 2 (graphFlux : V → V) := by
  rw [← lipschitzOnWith_univ]
  apply convex_univ.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun vector _ => (hasFDerivAt_graphFlux vector).hasFDerivWithinAt)
  intro vector _
  exact_mod_cast graphPrincipal_norm_le_two vector

theorem graphFlux_monotone (first second : V) :
    0 ≤ inner ℝ (graphFlux first - graphFlux second) (first - second) := by
  let direction := first - second
  let path : ℝ → V := fun time => second + time • direction
  have hpath (time : ℝ) : HasDerivAt path direction time := by
    simpa only [path, id_eq, one_smul] using!
      ((hasDerivAt_id time).smul_const direction).const_add second
  have hflux (time : ℝ) : HasDerivAt (fun time => graphFlux (path time))
      (graphPrincipal (path time) direction) time :=
    (hasFDerivAt_graphFlux (path time)).comp_hasDerivAt time (hpath time)
  have hscalar (time : ℝ) : HasDerivAt (fun time => inner ℝ (graphFlux (path time)) direction)
      (inner ℝ (graphPrincipal (path time) direction) direction) time :=
    by simpa only [inner_zero_right, zero_add] using
      (hflux time).inner ℝ (hasDerivAt_const time direction)
  have hnonnegative (time : ℝ) : 0 ≤ inner ℝ (graphPrincipal (path time) direction) direction := by
    rw [real_inner_comm]
    exact (div_nonneg (sq_nonneg _) (pow_pos (graphWeight_pos _) 3).le).trans
      (graphPrincipal_lower_bound (path time) direction)
  have hmonotone := monotone_of_hasDerivAt_nonneg hscalar (fun time => hnonnegative time)
  have h := hmonotone (show (0 : ℝ) ≤ 1 by norm_num)
  have hzero : path 0 = second := by simp only [path, zero_smul, add_zero]
  have hone : path 1 = first := by simp only [path, direction, one_smul]; abel
  change inner ℝ (graphFlux (path 0)) direction ≤
    inner ℝ (graphFlux (path 1)) direction at h
  rw [hzero, hone] at h
  simpa only [inner_sub_left] using sub_nonneg.mpr h

def viscousGraphFlux (viscosity : ℝ) (gradient : V) : V :=
  graphFlux gradient + viscosity • gradient

theorem viscousGraphFlux_strongly_monotone (viscosity : ℝ) (first second : V) :
    viscosity * ‖first - second‖ ^ 2 ≤
      inner ℝ (viscousGraphFlux viscosity first - viscousGraphFlux viscosity second) (first - second) := by
  have h := graphFlux_monotone first second
  have hequal : viscousGraphFlux viscosity first - viscousGraphFlux viscosity second =
      graphFlux first - graphFlux second + viscosity • (first - second) := by
    simp only [viscousGraphFlux, smul_sub]
    abel
  rw [hequal, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith

theorem viscousGraphFlux_lipschitz (viscosity : ℝ) :
    LipschitzWith (2 + ‖viscosity‖₊) (viscousGraphFlux viscosity : V → V) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro first second
  have hflux := graphFlux_lipschitz.norm_sub_le first second
  calc
    ‖viscousGraphFlux viscosity first - viscousGraphFlux viscosity second‖ =
        ‖(graphFlux first - graphFlux second) + viscosity • (first - second)‖ := by
      congr 1
      simp only [viscousGraphFlux, smul_sub]
      abel
    _ ≤ ‖graphFlux first - graphFlux second‖ + ‖viscosity • (first - second)‖ := norm_add_le _ _
    _ ≤ 2 * ‖first - second‖ + ‖viscosity‖ * ‖first - second‖ := by
      rw [norm_smul]
      exact add_le_add_left hflux _
    _ = (↑(2 + ‖viscosity‖₊) : ℝ) * ‖first - second‖ := by
      simp only [NNReal.coe_add, NNReal.coe_ofNat, coe_nnNorm]
      ring

end

end JSPPenrose.Jang
