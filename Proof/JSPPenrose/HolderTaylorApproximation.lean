module

public import JSPPenrose.CoordinateConstraints
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! An actual affine Taylor approximation from a common gradient Holder bound. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose

open Metric Set
open scoped RealInnerProductSpace

theorem gradient_difference_norm_eq_fderiv_difference
    (function : SpatialPoint → ℝ) (first second : SpatialPoint) :
    ‖gradient function first - gradient function second‖ =
      ‖fderiv ℝ function first - fderiv ℝ function second‖ := by
  change ‖(InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ function first) -
      (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ function second)‖ = _
  rw [← map_sub]
  exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map _

theorem affine_taylor_error_le_of_gradient_holder
    (function : SpatialPoint → ℝ) (center : SpatialPoint)
    (radius outerRadius constant exponent : ℝ)
    (hradius : 0 ≤ radius) (hradii : radius < outerRadius)
    (hconstant : 0 ≤ constant) (hexponent : 0 ≤ exponent)
    (hdifferentiable : ∀ point ∈ ball center outerRadius, DifferentiableAt ℝ function point)
    (hholder : ∀ point ∈ ball center outerRadius,
      ‖gradient function point - gradient function center‖ ≤
        constant * dist point center ^ exponent)
    (point : SpatialPoint) (hpoint : point ∈ closedBall center radius) :
    |function point - function center - fderiv ℝ function center (point - center)| ≤
      constant * radius ^ exponent * radius := by
  let remainder : SpatialPoint → ℝ := fun other =>
    function other - function center - fderiv ℝ function center (other - center)
  let derivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ := fun other =>
    fderiv ℝ function other - fderiv ℝ function center
  have hsubset : closedBall center radius ⊆ ball center outerRadius :=
    closedBall_subset_ball hradii
  have hderivative (other : SpatialPoint) (hother : other ∈ closedBall center radius) :
      HasFDerivWithinAt remainder (derivative other) (closedBall center radius) other := by
    have hlinear := (fderiv ℝ function center).hasFDerivAt.comp other
      ((hasFDerivAt_id other).sub_const center)
    have hactual := ((hdifferentiable other (hsubset hother)).hasFDerivAt.sub_const
      (function center)).sub hlinear
    simp only [id_eq, ContinuousLinearMap.comp_id] at hactual
    apply hactual.hasFDerivWithinAt.congr'
    · intro location hlocation
      simp only [remainder, Pi.sub_apply, Function.comp_apply]
    · exact hother
  have hbound (other : SpatialPoint) (hother : other ∈ closedBall center radius) :
      ‖derivative other‖ ≤ constant * radius ^ exponent := by
    change ‖fderiv ℝ function other - fderiv ℝ function center‖ ≤ _
    rw [← gradient_difference_norm_eq_fderiv_difference]
    exact (hholder other (hsubset hother)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hother hexponent) hconstant)
  have hmean := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hderivative hbound
    (convex_closedBall center radius) (mem_closedBall_self hradius) hpoint
  have hzero : remainder center = 0 := by
    simp only [remainder, sub_self, map_zero]
  rw [hzero, sub_zero] at hmean
  have hdistance : ‖point - center‖ ≤ radius := by
    simpa only [dist_eq_norm] using (mem_closedBall.mp hpoint)
  have hfinal := hmean.trans (mul_le_mul_of_nonneg_left hdistance
    (mul_nonneg hconstant (Real.rpow_nonneg hradius _)))
  simpa only [remainder, Real.norm_eq_abs] using hfinal

theorem affine_taylor_error_power_bound
    (function : SpatialPoint → ℝ) (center : SpatialPoint)
    (radius outerRadius constant exponent : ℝ)
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (hconstant : 0 ≤ constant) (hexponent : 0 ≤ exponent)
    (hdifferentiable : ∀ point ∈ ball center outerRadius, DifferentiableAt ℝ function point)
    (hholder : ∀ point ∈ ball center outerRadius,
      ‖gradient function point - gradient function center‖ ≤
        constant * dist point center ^ exponent)
    (point : SpatialPoint) (hpoint : point ∈ closedBall center radius) :
    |function point - function center - fderiv ℝ function center (point - center)| ≤
      constant * radius ^ (1 + exponent) := by
  have h := affine_taylor_error_le_of_gradient_holder function center radius outerRadius
    constant exponent hradius.le hradii hconstant hexponent hdifferentiable hholder point hpoint
  have hpower : radius ^ (1 + exponent) = radius ^ exponent * radius := by
    rw [add_comm, Real.rpow_add hradius, Real.rpow_one]
  simpa only [hpower, mul_assoc] using h

end JSPPenrose
