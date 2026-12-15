import JSPPenrose.HorizonPolarChart

/-! Every chart at the horizon contains a tail of the unique interior ray with the limiting direction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}

namespace Patch
variable (D : Patch S) {z : SpatialPoint}

open SchwarzschildGraph Static.Isotropic.Realization

variable {D} {future : Bool}

open Kruskal
variable {F : Static.Isotropic.Realization S C} {g : SpatialPoint → Kruskal.Space}

open ContinuousLinearMap
namespace Parameter
variable (R : Parameter D F) {a : SpatialPoint → SpatialPoint}

lemma level_pos (sq : Bool) {t : ℝ} (ht : 0 < t) : 0 < level sq t := by
  cases sq <;> simp [level, ht, sq_pos_of_pos ht]

lemma level_inj {sq : Bool} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : level sq s = level sq t) : s = t := by
  cases sq <;> simp only [level,Bool.false_eq_true,↓reduceIte] at h
  · exact h
  nlinarith

include R in
lemma sphere_tail (hm : 0 < m) (h0 : D.N D.p = 0) (ha : D.Extends C.angle a)
    (hu : ∀ᶠ y in 𝓝 D.p, ‖a y‖ = 1) {V : Set SpatialPoint} (hv : V ∈ 𝓝 D.p) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∃ y ∈ V, 0 < D.A.t y ∧ P.L (D.j y) = l ∧
      C.angle (D.j y) = a D.p := by
  let E := {y | y ∈ V ∧ (0 < R.T y ↔ 0 < D.A.t y) ∧
    (0 < D.A.t y → R.T y = level R.sq (P.L (D.j y))) ∧
    (0 < D.A.t y → a y = C.angle (D.j y)) ∧ ‖polar R.T a y‖ = 1 + R.T y}
  have he : E ∈ 𝓝 D.p := inter_mem hv (inter_mem R.interior (inter_mem R.agrees.2
    (inter_mem ha.2 (polar_length R.agrees.1.self_of_nhds R.zero hu))))
  have hi := image_mem_map (m := polar R.T a) he
  rw [R.open_polar hm h0 ha hu] at hi
  have hc : ContinuousAt (fun l : ℝ => (1 + level R.sq l) • a D.p) 0 := by
    cases hc' : R.sq <;> simp [level] <;> fun_prop
  have hl := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simp only [show level R.sq 0 = 0 by simp [level],add_zero,one_smul] at hl
  filter_upwards [hl.eventually hi,self_mem_nhdsWithin] with l hh ht
  obtain ⟨y,⟨hy,hj,hs,hA,hn⟩,hp⟩ := hh
  have ht' := level_pos R.sq (show 0 < l from ht)
  have hr : 0 < 1 + level R.sq l := by linarith
  have hT : R.T y = level R.sq l := by
    rw [hp,norm_smul,hu.self_of_nhds,Real.norm_of_nonneg hr.le,mul_one] at hn
    exact (add_left_cancel hn).symm
  have hx := hj.mp (hT.symm ▸ ht')
  refine ⟨y,hy,hx,level_inj (P.positive _) ht ((hs hx).symm.trans hT),?_⟩
  rw [← hA hx]
  unfold polar at hp
  rw [hT] at hp
  exact smul_right_injective _ hr.ne' hp

end Parameter
end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
