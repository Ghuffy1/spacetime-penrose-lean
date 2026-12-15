module

public import JSPPenrose.SpatialL2Flux
public import JSPPenrose.StronglyMonotoneInverse
public import Mathlib.Tactic.Abel

/-!
A monotone spatial flux gives a strongly monotone principal map on an
energy space after positive viscosity and capillarity are added.
-/

@[expose] public section

namespace JSPPenrose.HilbertFlux

noncomputable section

open MeasureTheory
open scoped NNReal RealInnerProductSpace

variable {X V H : Type*} [NormedAddCommGroup X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {measure : Measure X}

def principal (flux : X → V → V)
    (hcontinuous : Continuous (fun pair : X × V => flux pair.1 pair.2))
    (constant : ℝ≥0) (hlipschitz : ∀ point, LipschitzWith constant (flux point))
    (hzero : ∀ point, flux point 0 = 0)
    (gradient : H →L[ℝ] Lp V 2 measure) (value : H →L[ℝ] Lp ℝ 2 measure)
    (viscosity capillarity : ℝ) (function : H) : H :=
  gradient.adjoint (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient function)) +
    viscosity • gradient.adjoint (gradient function) + capillarity • value.adjoint (value function)

theorem principal_pairing (flux : X → V → V)
    (hcontinuous : Continuous (fun pair : X × V => flux pair.1 pair.2))
    (constant : ℝ≥0) (hlipschitz : ∀ point, LipschitzWith constant (flux point))
    (hzero : ∀ point, flux point 0 = 0)
    (gradient : H →L[ℝ] Lp V 2 measure) (value : H →L[ℝ] Lp ℝ 2 measure)
    (viscosity capillarity : ℝ) (function test : H) :
    inner ℝ (principal flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity function) test =
      inner ℝ (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient function)) (gradient test) +
        viscosity * inner ℝ (gradient function) (gradient test) +
        capillarity * inner ℝ (value function) (value test) := by
  simp only [principal, inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]

theorem principal_strongly_monotone (flux : X → V → V)
    (hcontinuous : Continuous (fun pair : X × V => flux pair.1 pair.2))
    (constant : ℝ≥0) (hlipschitz : ∀ point, LipschitzWith constant (flux point))
    (hzero : ∀ point, flux point 0 = 0)
    (hmonotone : ∀ point first second,
      0 ≤ inner ℝ (flux point first - flux point second) (first - second))
    (gradient : H →L[ℝ] Lp V 2 measure) (value : H →L[ℝ] Lp ℝ 2 measure)
    (henergy : ∀ function : H, ‖function‖ ^ 2 = ‖gradient function‖ ^ 2 + ‖value function‖ ^ 2)
    (viscosity capillarity : ℝ) (first second : H) :
    min viscosity capillarity * ‖first - second‖ ^ 2 ≤
      inner ℝ (principal flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity first -
        principal flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity second)
          (first - second) := by
  have hflux := SpatialL2Flux.lift_monotone flux hcontinuous constant hlipschitz hzero
    hmonotone (gradient first) (gradient second)
  rw [← map_sub] at hflux
  have hgradient := mul_le_mul_of_nonneg_right (min_le_left viscosity capillarity)
    (sq_nonneg ‖gradient (first - second)‖)
  have hvalue := mul_le_mul_of_nonneg_right (min_le_right viscosity capillarity)
    (sq_nonneg ‖value (first - second)‖)
  have hgradientPair : inner ℝ (gradient first) (gradient (first - second)) -
      inner ℝ (gradient second) (gradient (first - second)) = ‖gradient (first - second)‖ ^ 2 := by
    rw [← inner_sub_left, ← map_sub, real_inner_self_eq_norm_sq]
  have hvaluePair : inner ℝ (value first) (value (first - second)) -
      inner ℝ (value second) (value (first - second)) = ‖value (first - second)‖ ^ 2 := by
    rw [← inner_sub_left, ← map_sub, real_inner_self_eq_norm_sq]
  have hfluxPair :
      inner ℝ (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient first))
          (gradient (first - second)) -
        inner ℝ (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient second))
          (gradient (first - second)) =
        inner ℝ (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient first) -
          SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient second))
          (gradient (first - second)) := by rw [inner_sub_left]
  have hpair :
      inner ℝ (principal flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity first -
        principal flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity second)
          (first - second) =
      inner ℝ (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient first) -
        SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient second))
          (gradient (first - second)) + viscosity * ‖gradient (first - second)‖ ^ 2 +
            capillarity * ‖value (first - second)‖ ^ 2 := by
    rw [inner_sub_left, principal_pairing, principal_pairing]
    calc
      _ = (inner ℝ (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient first))
              (gradient (first - second)) -
            inner ℝ (SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient second))
              (gradient (first - second))) +
          viscosity * (inner ℝ (gradient first) (gradient (first - second)) -
            inner ℝ (gradient second) (gradient (first - second))) +
          capillarity * (inner ℝ (value first) (value (first - second)) -
            inner ℝ (value second) (value (first - second))) := by ring
      _ = _ := by rw [hfluxPair, hgradientPair, hvaluePair]
  rw [hpair, henergy]
  linarith

theorem principal_lipschitz_bound (flux : X → V → V)
    (hcontinuous : Continuous (fun pair : X × V => flux pair.1 pair.2))
    (constant : ℝ≥0) (hlipschitz : ∀ point, LipschitzWith constant (flux point))
    (hzero : ∀ point, flux point 0 = 0)
    (gradient : H →L[ℝ] Lp V 2 measure) (value : H →L[ℝ] Lp ℝ 2 measure)
    (viscosity capillarity : ℝ) (first second : H) :
    ‖principal flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity first -
        principal flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity second‖ ≤
      ((constant + |viscosity|) * ‖gradient.adjoint‖ * ‖gradient‖ +
        |capillarity| * ‖value.adjoint‖ * ‖value‖) * ‖first - second‖ := by
  let difference := first - second
  let fluxDifference := SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient first) -
    SpatialL2Flux.lift flux hcontinuous constant hlipschitz hzero (gradient second)
  have hflux : ‖fluxDifference‖ ≤ constant * (‖gradient‖ * ‖difference‖) := by
    have h := (SpatialL2Flux.lift_lipschitz flux hcontinuous constant hlipschitz hzero).norm_sub_le
      (gradient first) (gradient second)
    rw [← map_sub] at h
    exact h.trans (mul_le_mul_of_nonneg_left (gradient.le_opNorm difference) constant.coe_nonneg)
  have hsplit : principal flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity first -
      principal flux hcontinuous constant hlipschitz hzero gradient value viscosity capillarity second =
      gradient.adjoint fluxDifference + viscosity • gradient.adjoint (gradient difference) +
        capillarity • value.adjoint (value difference) := by
    simp only [principal, fluxDifference, difference, map_sub, smul_sub]
    abel
  have hfirst : ‖gradient.adjoint fluxDifference‖ ≤
      ‖gradient.adjoint‖ * (constant * (‖gradient‖ * ‖difference‖)) :=
    (gradient.adjoint.le_opNorm _).trans (mul_le_mul_of_nonneg_left hflux (norm_nonneg _))
  have hsecond : ‖viscosity • gradient.adjoint (gradient difference)‖ ≤
      |viscosity| * (‖gradient.adjoint‖ * (‖gradient‖ * ‖difference‖)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((gradient.adjoint.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (gradient.le_opNorm difference) (norm_nonneg _))) (abs_nonneg _)
  have hthird : ‖capillarity • value.adjoint (value difference)‖ ≤
      |capillarity| * (‖value.adjoint‖ * (‖value‖ * ‖difference‖)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((value.adjoint.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (value.le_opNorm difference) (norm_nonneg _))) (abs_nonneg _)
  rw [hsplit]
  calc
    _ ≤ (‖gradient.adjoint fluxDifference‖ + ‖viscosity • gradient.adjoint (gradient difference)‖) +
        ‖capillarity • value.adjoint (value difference)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖gradient.adjoint‖ * (constant * (‖gradient‖ * ‖difference‖)) +
        |viscosity| * (‖gradient.adjoint‖ * (‖gradient‖ * ‖difference‖))) +
        |capillarity| * (‖value.adjoint‖ * (‖value‖ * ‖difference‖)) :=
      add_le_add (add_le_add hfirst hsecond) hthird
    _ = _ := by dsimp only [difference]; ring

end

end JSPPenrose.HilbertFlux
