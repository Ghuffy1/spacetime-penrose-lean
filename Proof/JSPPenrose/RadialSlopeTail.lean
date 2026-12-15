module

public import EllipticPdes.Extension.Cutoff
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import JSPPenrose.MetricProfilePrincipal

/-! A smooth monotone radial term vanishes on a prescribed closed slope ball. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Metric Set
open scoped ContDiff NNReal RealInnerProductSpace

def radialSlopeTail (threshold : ℝ) (slope : SpatialPoint) : SpatialPoint :=
  Real.smoothTransition (‖slope‖ ^ 2 - threshold ^ 2) • slope

def radialSlopeTailDerivative (threshold : ℝ) (slope : SpatialPoint) :
    SpatialPoint →L[ℝ] SpatialPoint :=
  Real.smoothTransition (‖slope‖ ^ 2 - threshold ^ 2) • ContinuousLinearMap.id ℝ SpatialPoint +
    (deriv Real.smoothTransition (‖slope‖ ^ 2 - threshold ^ 2) •
      ((2 : ℝ) • innerSL ℝ slope)).smulRight slope

theorem radialSlopeTail_contDiff (threshold : ℝ) : ContDiff ℝ ∞ (radialSlopeTail threshold) := by
  exact (Real.smoothTransition.contDiff.comp
    ((contDiff_id.norm_sq ℝ).sub contDiff_const)).smul contDiff_id

theorem radialSlopeTail_eq_zero (threshold : ℝ) (hthreshold : 0 ≤ threshold)
    (slope : SpatialPoint) (hslope : ‖slope‖ ≤ threshold) :
    radialSlopeTail threshold slope = 0 := by
  have hsquare := (sq_le_sq₀ (norm_nonneg slope) hthreshold).mpr hslope
  rw [radialSlopeTail, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hsquare), zero_smul]

theorem hasFDerivAt_radialSlopeTail (threshold : ℝ) (slope : SpatialPoint) :
    HasFDerivAt (radialSlopeTail threshold) (radialSlopeTailDerivative threshold slope) slope := by
  have htransition : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (‖slope‖ ^ 2 - threshold ^ 2)) (‖slope‖ ^ 2 - threshold ^ 2) :=
    ((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable
      (by norm_num) _).hasDerivAt
  have hargument := (hasStrictFDerivAt_norm_sq slope).hasFDerivAt.sub_const (threshold ^ 2)
  have hcoefficient := htransition.comp_hasFDerivAt slope hargument
  have hf : radialSlopeTail threshold =
      (fun v : SpatialPoint => Real.smoothTransition (‖v‖ ^ 2 - threshold ^ 2)) • id := by
    funext v
    rfl
  rw [hf]
  simpa only [radialSlopeTailDerivative, Function.comp_def, id_eq,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] using
    hcoefficient.smul (hasFDerivAt_id slope)

theorem radialSlopeTailDerivative_quadratic (threshold : ℝ) (slope vector : SpatialPoint) :
    inner ℝ vector (radialSlopeTailDerivative threshold slope vector) =
      Real.smoothTransition (‖slope‖ ^ 2 - threshold ^ 2) * ‖vector‖ ^ 2 +
        2 * deriv Real.smoothTransition (‖slope‖ ^ 2 - threshold ^ 2) * (inner ℝ slope vector) ^ 2 := by
  simp only [radialSlopeTailDerivative, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul]
  rw [real_inner_comm vector slope]
  ring

theorem radialSlopeTailDerivative_nonnegative (threshold : ℝ) (slope vector : SpatialPoint) :
    0 ≤ inner ℝ vector (radialSlopeTailDerivative threshold slope vector) := by
  rw [radialSlopeTailDerivative_quadratic]
  exact add_nonneg
    (mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) Real.smoothTransition.monotone.deriv_nonneg)
      (sq_nonneg _))

theorem radialSlopeTailDerivative_lower_outside (threshold : ℝ) (hthreshold : 0 ≤ threshold)
    (slope : SpatialPoint) (hslope : threshold + 1 ≤ ‖slope‖) (vector : SpatialPoint) :
    ‖vector‖ ^ 2 ≤ inner ℝ vector (radialSlopeTailDerivative threshold slope vector) := by
  have hsquare := (sq_le_sq₀ (by linarith : 0 ≤ threshold + 1) (norm_nonneg slope)).mpr hslope
  have hargument : 1 ≤ ‖slope‖ ^ 2 - threshold ^ 2 := by nlinarith
  rw [radialSlopeTailDerivative_quadratic, Real.smoothTransition.one_of_one_le hargument, one_mul]
  exact le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) Real.smoothTransition.monotone.deriv_nonneg)
      (sq_nonneg _))

theorem radialSlopeTailDerivative_norm_le (threshold bound : ℝ) (hbound : 0 ≤ bound)
    (hderivativeBound : ∀ value, |deriv Real.smoothTransition value| ≤ bound) (slope : SpatialPoint) :
    ‖radialSlopeTailDerivative threshold slope‖ ≤ 1 + 2 * bound * (threshold ^ 2 + 1) := by
  have hweighted : |deriv Real.smoothTransition (‖slope‖ ^ 2 - threshold ^ 2)| * ‖slope‖ ^ 2 ≤
      bound * (threshold ^ 2 + 1) := by
    by_cases htransition : ‖slope‖ ^ 2 - threshold ^ 2 ∈ Icc (0 : ℝ) 1
    · have hsquare : ‖slope‖ ^ 2 ≤ threshold ^ 2 + 1 := by linarith [htransition.2]
      exact mul_le_mul (hderivativeBound _) hsquare (sq_nonneg _) hbound
    · rw [EllipticPdes.Extension.deriv_smoothTransition_eq_zero htransition, abs_zero, zero_mul]
      exact mul_nonneg hbound (by positivity)
  have hcoefficient : |Real.smoothTransition (‖slope‖ ^ 2 - threshold ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  calc
    _ ≤ ‖Real.smoothTransition (‖slope‖ ^ 2 - threshold ^ 2) • ContinuousLinearMap.id ℝ SpatialPoint‖ +
        ‖(deriv Real.smoothTransition (‖slope‖ ^ 2 - threshold ^ 2) •
          ((2 : ℝ) • innerSL ℝ slope)).smulRight slope‖ := norm_add_le _ _
    _ = |Real.smoothTransition (‖slope‖ ^ 2 - threshold ^ 2)| +
        2 * (|deriv Real.smoothTransition (‖slope‖ ^ 2 - threshold ^ 2)| * ‖slope‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one,
        ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
        norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
      rw [abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      ring
    _ ≤ 1 + 2 * (bound * (threshold ^ 2 + 1)) :=
      add_le_add hcoefficient (mul_le_mul_of_nonneg_left hweighted (by norm_num))
    _ = _ := by ring

theorem exists_radialSlopeTail_lipschitz (threshold : ℝ) :
    ∃ constant : ℝ≥0, 0 < constant ∧ LipschitzWith constant (radialSlopeTail threshold) := by
  obtain ⟨bound, hbound, hderivativeBound⟩ := EllipticPdes.Extension.exists_bound_deriv_smoothTransition
  let constant : ℝ≥0 := ⟨1 + 2 * bound * (threshold ^ 2 + 1), by positivity⟩
  refine ⟨constant, by change (0 : ℝ) < 1 + 2 * bound * (threshold ^ 2 + 1); positivity, ?_⟩
  apply lipschitzWith_of_nnNorm_fderiv_le
    (fun slope => (hasFDerivAt_radialSlopeTail threshold slope).differentiableAt)
  intro slope
  have hnorm := radialSlopeTailDerivative_norm_le threshold bound hbound hderivativeBound slope
  rw [← (hasFDerivAt_radialSlopeTail threshold slope).fderiv] at hnorm
  exact_mod_cast hnorm

end

end JSPPenrose.CoupledWarp
