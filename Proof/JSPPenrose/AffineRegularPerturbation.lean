module

public import JSPPenrose.SurfaceMetricCalculus
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
Arbitrarily small affine perturbations make a scalar function on a
two-dimensional chart regular at its zero level. Bad three-dimensional
parameters form the image of the two-dimensional first-jet map.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AffineRegularPerturbation

noncomputable section

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff Topology ENNReal

def affine (parameter : SpatialPoint) (point : SurfacePoint) : ℝ :=
  parameter 0 + parameter 1 * point 0 + parameter 2 * point 1

def perturb (function : SurfacePoint → ℝ) (parameter : SpatialPoint) : SurfacePoint → ℝ :=
  fun point => function point + affine parameter point

def criticalJet (function : SurfacePoint → ℝ) (point : SurfacePoint) : SpatialPoint :=
  EuclideanSpace.single 0
      (-function point + point 0 * SurfaceCalculus.partialDerivative 0 function point +
        point 1 * SurfaceCalculus.partialDerivative 1 function point) +
    EuclideanSpace.single 1 (-SurfaceCalculus.partialDerivative 0 function point) +
      EuclideanSpace.single 2 (-SurfaceCalculus.partialDerivative 1 function point)

theorem affine_contDiff (parameter : SpatialPoint) : ContDiff ℝ ∞ (affine parameter) := by
  unfold affine
  exact (contDiff_const.add
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).add
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

theorem affine_hasFDerivAt (parameter : SpatialPoint) (point : SurfacePoint) :
    HasFDerivAt (affine parameter)
      (parameter 1 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        parameter 2 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) point := by
  simpa +instances only [affine, Pi.add_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, zero_add] using!
    ((hasFDerivAt_const (parameter 0) point).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul (parameter 1))).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul (parameter 2))

theorem criticalJet_contDiffAt {function : SurfacePoint → ℝ} {point : SurfacePoint}
    (hfunction : ContDiffAt ℝ 2 function point) : ContDiffAt ℝ 1 (criticalJet function) point := by
  have hderivative := hfunction.fderiv_right (m := 1) (by norm_num)
  have hfirst : ContDiffAt ℝ 1 (SurfaceCalculus.partialDerivative 0 function) point := by
    exact hderivative.clm_apply contDiffAt_const
  have hsecond : ContDiffAt ℝ 1 (SurfaceCalculus.partialDerivative 1 function) point := by
    exact hderivative.clm_apply contDiffAt_const
  have hvalue : ContDiffAt ℝ 1 (fun point => -function point +
      point 0 * SurfaceCalculus.partialDerivative 0 function point +
      point 1 * SurfaceCalculus.partialDerivative 1 function point) point :=
    ((hfunction.of_le (by norm_num)).neg.add
      ((EuclideanSpace.proj (0 : Fin 2)).contDiff.contDiffAt.mul hfirst)).add
      ((EuclideanSpace.proj (1 : Fin 2)).contDiff.contDiffAt.mul hsecond)
  have hequality : criticalJet function = fun point =>
      (-function point + point 0 * SurfaceCalculus.partialDerivative 0 function point +
        point 1 * SurfaceCalculus.partialDerivative 1 function point) • EuclideanSpace.single 0 1 +
      (-SurfaceCalculus.partialDerivative 0 function point) • EuclideanSpace.single 1 1 +
      (-SurfaceCalculus.partialDerivative 1 function point) • EuclideanSpace.single 2 1 := by
    funext point
    ext index
    fin_cases index <;> simp [criticalJet, PiLp.single_apply]
  rw [hequality]
  exact ((hvalue.smul contDiffAt_const).add (hfirst.neg.smul contDiffAt_const)).add
    (hsecond.neg.smul contDiffAt_const)

theorem parameter_eq_criticalJet_of_singular_zero {function : SurfacePoint → ℝ}
    {parameter : SpatialPoint} {point : SurfacePoint}
    (hfunction : DifferentiableAt ℝ function point)
    (hzero : perturb function parameter point = 0)
    (hsingular : fderiv ℝ (perturb function parameter) point = 0) :
    parameter = criticalJet function point := by
  have hderivative := hfunction.hasFDerivAt.add (affine_hasFDerivAt parameter point)
  have hfirst := congrArg (fun derivative : SurfacePoint →L[ℝ] ℝ =>
    derivative (EuclideanSpace.basisFun (Fin 2) ℝ 0)) (hderivative.fderiv.symm.trans hsingular)
  have hsecond := congrArg (fun derivative : SurfacePoint →L[ℝ] ℝ =>
    derivative (EuclideanSpace.basisFun (Fin 2) ℝ 1)) (hderivative.fderiv.symm.trans hsingular)
  have hfirstValue : SurfaceCalculus.partialDerivative 0 function point + parameter 1 = 0 := by
    simpa [SurfaceCalculus.partialDerivative, SurfaceCalculus.direction,
      EuclideanSpace.basisFun_apply, PiLp.single_apply] using hfirst
  have hsecondValue : SurfaceCalculus.partialDerivative 1 function point + parameter 2 = 0 := by
    simpa [SurfaceCalculus.partialDerivative, SurfaceCalculus.direction,
      EuclideanSpace.basisFun_apply, PiLp.single_apply] using hsecond
  change function point + (parameter 0 + parameter 1 * point 0 + parameter 2 * point 1) = 0 at hzero
  have hfirstWeighted := congrArg (fun value : ℝ => value * point 0) hfirstValue
  have hsecondWeighted := congrArg (fun value : ℝ => value * point 1) hsecondValue
  ext index
  fin_cases index <;> simp only [criticalJet, PiLp.add_apply, PiLp.single_apply] <;>
    norm_num <;>
      nlinarith only [hzero, hfirstValue, hsecondValue, hfirstWeighted, hsecondWeighted]

theorem dense_regular_parameters {function : SurfacePoint → ℝ} {domain : Set SurfacePoint}
    (hopen : IsOpen domain) (hfunction : ContDiffOn ℝ 2 function domain) :
    Dense {parameter : SpatialPoint | ∀ point ∈ domain, perturb function parameter point = 0 →
      fderiv ℝ (perturb function parameter) point ≠ 0} := by
  have hjet : DifferentiableOn ℝ (criticalJet function) domain := by
    intro point hpoint
    exact ((criticalJet_contDiffAt ((hfunction point hpoint).contDiffAt
      (hopen.mem_nhds hpoint))).differentiableAt one_ne_zero).differentiableWithinAt
  have hdimension : dimH domain < Module.finrank ℝ SpatialPoint := by
    have hbound := (dimH_mono (subset_univ domain)).trans_eq (Real.dimH_univ_eq_finrank SurfacePoint)
    have htwo : (Module.finrank ℝ SurfacePoint : ℝ≥0∞) < Module.finrank ℝ SpatialPoint := by
      norm_num [SurfacePoint, SpatialPoint]
    exact hbound.trans_lt htwo
  have hdense := hjet.dense_compl_image_of_dimH_lt_finrank hdimension
  apply hdense.mono
  intro parameter houtside point hpoint hzero hsingular
  apply houtside
  refine ⟨point, hpoint, ?_⟩
  exact (parameter_eq_criticalJet_of_singular_zero
    (((hfunction point hpoint).contDiffAt (hopen.mem_nhds hpoint)).differentiableAt (by norm_num))
    hzero hsingular).symm

theorem exists_small_regular_parameter {function : SurfacePoint → ℝ} {domain : Set SurfacePoint}
    (hopen : IsOpen domain) (hfunction : ContDiffOn ℝ 2 function domain)
    {size : ℝ} (hsize : 0 < size) :
    ∃ parameter : SpatialPoint, ‖parameter‖ < size ∧
      ∀ point ∈ domain, perturb function parameter point = 0 →
        fderiv ℝ (perturb function parameter) point ≠ 0 := by
  obtain ⟨parameter, hregular, hball⟩ := (dense_regular_parameters hopen hfunction).exists_mem_open
    (Metric.isOpen_ball : IsOpen (Metric.ball (0 : SpatialPoint) size))
    ⟨0, Metric.mem_ball_self hsize⟩
  refine ⟨parameter, ?_, hregular⟩
  simpa only [Metric.mem_ball, dist_zero_right] using hball

theorem affine_value_bound (parameter : SpatialPoint) (point : SurfacePoint) :
    |affine parameter point| ≤ ‖parameter‖ * (1 + 2 * ‖point‖) := by
  have hp (index : SpatialIndex) : |parameter index| ≤ ‖parameter‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le parameter index
  have hx (index : Fin 2) : |point index| ≤ ‖point‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le point index
  have hfirst : |parameter 1 * point 0| ≤ ‖parameter‖ * ‖point‖ := by
    rw [abs_mul]
    exact mul_le_mul (hp 1) (hx 0) (abs_nonneg _) (norm_nonneg _)
  have hsecond : |parameter 2 * point 1| ≤ ‖parameter‖ * ‖point‖ := by
    rw [abs_mul]
    exact mul_le_mul (hp 2) (hx 1) (abs_nonneg _) (norm_nonneg _)
  have h := (abs_add_le (parameter 0 + parameter 1 * point 0) (parameter 2 * point 1)).trans
    (add_le_add_left ((abs_add_le (parameter 0) (parameter 1 * point 0)).trans
      (add_le_add (hp 0) hfirst)) _)
  change |affine parameter point| ≤ _ at h
  nlinarith only [h, hsecond]

theorem affine_derivative_bound (parameter : SpatialPoint) (point : SurfacePoint) :
    ‖fderiv ℝ (affine parameter) point‖ ≤ ‖parameter‖ *
      (‖(EuclideanSpace.proj (0 : Fin 2) : SurfacePoint →L[ℝ] ℝ)‖ +
        ‖(EuclideanSpace.proj (1 : Fin 2) : SurfacePoint →L[ℝ] ℝ)‖) := by
  have hfirstParameter : |parameter 1| ≤ ‖parameter‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le parameter (1 : SpatialIndex)
  have hsecondParameter : |parameter 2| ≤ ‖parameter‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le parameter (2 : SpatialIndex)
  rw [(affine_hasFDerivAt parameter point).fderiv]
  calc
    _ ≤ ‖parameter 1 • (EuclideanSpace.proj (0 : Fin 2) : SurfacePoint →L[ℝ] ℝ)‖ +
        ‖parameter 2 • (EuclideanSpace.proj (1 : Fin 2) : SurfacePoint →L[ℝ] ℝ)‖ := norm_add_le _ _
    _ = |parameter 1| * ‖(EuclideanSpace.proj (0 : Fin 2) : SurfacePoint →L[ℝ] ℝ)‖ +
        |parameter 2| * ‖(EuclideanSpace.proj (1 : Fin 2) : SurfacePoint →L[ℝ] ℝ)‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖parameter‖ * ‖(EuclideanSpace.proj (0 : Fin 2) : SurfacePoint →L[ℝ] ℝ)‖ +
        ‖parameter‖ * ‖(EuclideanSpace.proj (1 : Fin 2) : SurfacePoint →L[ℝ] ℝ)‖ :=
      add_le_add
        (mul_le_mul_of_nonneg_right hfirstParameter (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hsecondParameter (norm_nonneg _))
    _ = _ := by ring

theorem affine_second_derivative (parameter : SpatialPoint) (point : SurfacePoint) :
    fderiv ℝ (fun other => fderiv ℝ (affine parameter) other) point = 0 := by
  have hconstant : (fun other => fderiv ℝ (affine parameter) other) =
      (fun _ => parameter 1 • (EuclideanSpace.proj (0 : Fin 2) : SurfacePoint →L[ℝ] ℝ) +
        parameter 2 • (EuclideanSpace.proj (1 : Fin 2) : SurfacePoint →L[ℝ] ℝ)) :=
    funext (fun other => (affine_hasFDerivAt parameter other).fderiv)
  rw [hconstant]
  exact fderiv_const_apply _

end

end JSPPenrose.AffineRegularPerturbation
