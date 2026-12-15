module

public import JSPPenrose.ScaledDecayBounds
public import JSPPenrose.ConstantHarmonicHessianHolder
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A fixed smooth bump supplies first and second derivative bounds at every radius. -/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter Metric Set
open scoped Topology ContDiff
open EllipticPdes.Sobolev

theorem exists_scaled_second_order_cutoff :
    ∃ constant ≥ (0 : ℝ), ∀ (center : SpatialPoint) (radius : ℝ), 0 < radius →
      ∃ cutoff : SpatialPoint → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) cutoff ∧ HasCompactSupport cutoff ∧
        tsupport cutoff = closedBall center (2 * radius) ∧
        (∀ point ∈ closedBall center radius, cutoff =ᶠ[𝓝 point] (fun _ => 1)) ∧
        (∀ point, |cutoff point| ≤ constant) ∧
        (∀ point row, |partialD row cutoff point| ≤ constant / radius) ∧
        (∀ point row column, |partialD row (partialD column cutoff) point| ≤
          constant / radius ^ 2) := by
  let unitCutoff : ContDiffBump (0 : SpatialPoint) :=
    { rIn := 3 / 2
      rOut := 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  obtain ⟨constant, hconstant, hderivatives⟩ :=
    unitCutoff.hasCompactSupport.exists_bound_iteratedFDeriv unitCutoff.contDiff 2
  refine ⟨constant, hconstant, ?_⟩
  intro center radius hradius
  let scaledCutoff : ContDiffBump center :=
    { rIn := (3 / 2) * radius
      rOut := 2 * radius
      rIn_pos := by positivity
      rIn_lt_rOut := by nlinarith }
  have hscaled : (scaledCutoff : SpatialPoint → ℝ) =
      fun point => unitCutoff (-(radius⁻¹ • center) + radius⁻¹ • point) := by
    funext point
    change (someContDiffBumpBase SpatialPoint).toFun ((2 * radius) / ((3 / 2) * radius))
        (((3 / 2) * radius)⁻¹ • (point - center)) =
      (someContDiffBumpBase SpatialPoint).toFun (2 / (3 / 2))
        ((3 / 2)⁻¹ • ((-(radius⁻¹ • center) + radius⁻¹ • point) - 0))
    rw [show (2 * radius) / ((3 / 2) * radius) = (2 : ℝ) / (3 / 2) by
      field_simp [hradius.ne'] <;> ring]
    congr 1
    rw [sub_zero, show -(radius⁻¹ • center) + radius⁻¹ • point =
      radius⁻¹ • (point - center) by rw [smul_sub, sub_eq_add_neg, add_comm]]
    simp only [mul_inv_rev, smul_smul]
    congr 1
    ring
  have hscaledDerivative (order : ℕ) (horder : order ≤ 2) (point : SpatialPoint) :
      ‖iteratedFDeriv ℝ order (scaledCutoff : SpatialPoint → ℝ) point‖ ≤
        (radius⁻¹) ^ order * constant := by
    rw [hscaled, iteratedFDeriv_affine_rescale (unitCutoff : SpatialPoint → ℝ)
      (-(radius⁻¹ • center)) radius⁻¹ (inv_pos.mpr hradius), norm_smul,
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hradius.le) order)]
    exact mul_le_mul_of_nonneg_left (hderivatives order horder _)
      (pow_nonneg (inv_nonneg.mpr hradius.le) order)
  refine ⟨scaledCutoff, scaledCutoff.contDiff, scaledCutoff.hasCompactSupport,
    scaledCutoff.tsupport_eq, ?_, ?_, ?_, ?_⟩
  · intro point hpoint
    apply scaledCutoff.eventuallyEq_one_of_mem_ball
    exact (closedBall_subset_ball (by dsimp only [scaledCutoff]; nlinarith)) hpoint
  · intro point
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, one_mul] using
      hscaledDerivative 0 (by norm_num) point
  · intro point row
    have hfirst : ‖fderiv ℝ (scaledCutoff : SpatialPoint → ℝ) point‖ ≤ constant / radius := by
      simpa only [norm_iteratedFDeriv_one, pow_one, div_eq_mul_inv, mul_comm] using
        hscaledDerivative 1 (by norm_num) point
    simpa only [← partialD_eq_partialDerivative, Real.norm_eq_abs] using
      (norm_partialDerivative_le (scaledCutoff : SpatialPoint → ℝ) point row).trans hfirst
  · intro point row column
    have hsecond : ‖iteratedFDeriv ℝ 2 (scaledCutoff : SpatialPoint → ℝ) point‖ ≤
        constant / radius ^ 2 := by
      simpa only [inv_pow, div_eq_mul_inv, mul_comm] using
        hscaledDerivative 2 le_rfl point
    have hcutoffAt : ContDiffAt ℝ 2 (scaledCutoff : SpatialPoint → ℝ) point :=
      scaledCutoff.contDiffAt
    simpa only [← partialD_eq_partialDerivative, Real.norm_eq_abs] using
      (norm_secondPartialDerivative_le hcutoffAt row column).trans hsecond

end

end JSPPenrose.CompactFlatHessian
