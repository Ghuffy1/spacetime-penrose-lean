module

public import JSPPenrose.NormalizedComparisonStep
public import JSPPenrose.CampanatoBallGeometry
public import JSPPenrose.CampanatoRMS

/-!
A fixed contraction ratio converts the actual normalized comparison
estimate into the coupled nonnegative excess recurrence. The hypotheses
use pointwise coefficient and source oscillation on the current ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

theorem exists_geometric_hessian_excess_step
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ harmonicConstant ≥ (0 : ℝ), ∃ correctionConstant ≥ (0 : ℝ),
      ∀ (ratio : ℝ), 0 < ratio → ratio < 1 / 2 →
      (4 * harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio)) *
        (((ratio / 8192) ^ 3)⁻¹) ≤ 1 / 4 →
      ∀ (coefficient : TensorField) (matrix : CovariantTensor) (function source : SpatialPoint → ℝ)
      (center : SpatialPoint) {radius : ℝ}, 0 < radius →
      (∀ row column, |matrix row column| ≤ matrixBound) →
      (∀ row column, |matrix row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        ⟪Elliptic.matrixCLM matrix vector, vector⟫) →
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      (Elliptic.matrixCLM matrix : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric →
      (∀ point ∈ closedBall center radius, ContDiffAt ℝ (⊤ : ℕ∞) coefficient point) →
      (∀ point ∈ closedBall center radius, ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall center radius, ContDiffAt ℝ (⊤ : ℕ∞) source point) →
      (∀ point ∈ closedBall center radius, principalValue coefficient function point = source point) →
      ∀ (coefficientModulus sourceModulus exponent : ℝ),
      0 ≤ coefficientModulus → 0 ≤ sourceModulus →
      (∀ point ∈ closedBall center radius, ∀ row column,
        |coefficient point row column - matrix row column| ≤ coefficientModulus * radius ^ exponent) →
      (∀ point ∈ closedBall center radius,
        |source point - source center| ≤ sourceModulus * radius ^ exponent) →
      let outer := closedBall center radius
      let inner := closedBall center ((ratio / 8192) * radius)
      let comparison :=
        (4 * harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) + 2) *
          correctionConstant * (((ratio / 8192) ^ 3)⁻¹)
      hessianRmsExcess function inner ≤ (1 / 2 : ℝ) * hessianRmsExcess function outer +
        Real.sqrt (18 * comparison) * radius ^ exponent *
          (sourceModulus + coefficientModulus *
            (‖hessianMean function outer‖ + hessianRmsExcess function outer)) := by
  obtain ⟨harmonicConstant, hharmonicConstant, correctionConstant, hcorrectionConstant, hstep⟩ :=
    exists_normalized_comparison_excess_step ellipticity matrixBound hellipticity hmatrixBound
  refine ⟨harmonicConstant, hharmonicConstant, correctionConstant, hcorrectionConstant, ?_⟩
  intro ratio hratio hratioSmall habsorption coefficient matrix function source center radius hradius
    hentries hclose hcoercive hoperator hsymmetric hcoefficient hfunction hsource hequation
    coefficientModulus sourceModulus exponent hcoefficientModulus hsourceModulus hcoefficientBound hsourceBound
  let outer := closedBall center radius
  let inner := closedBall center ((ratio / 8192) * radius)
  let factor := 4 * harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio)
  let comparison := (factor + 2) * correctionConstant * (((ratio / 8192) ^ 3)⁻¹)
  have hscale : 0 < radius / 2 := by positivity
  have hscaledRadius : radius / 2 * 2 = radius := by ring
  have hinnerRadius : radius / 2 * (ratio / 4096) = (ratio / 8192) * radius := by ring
  have hraw := hstep coefficient matrix function source center hscale
    hentries hclose hcoercive hoperator hsymmetric
    (by simpa only [hscaledRadius] using hcoefficient)
    (by simpa only [hscaledRadius] using hfunction)
    (by simpa only [hscaledRadius] using hsource)
    (by simpa only [hscaledRadius] using hequation)
    (coefficientModulus * radius ^ exponent) (sourceModulus * radius ^ exponent)
    (mul_nonneg hcoefficientModulus (Real.rpow_nonneg hradius.le _))
    (mul_nonneg hsourceModulus (Real.rpow_nonneg hradius.le _))
    (by simpa only [hscaledRadius] using hcoefficientBound)
    (by simpa only [hscaledRadius] using hsourceBound) hratio hratioSmall
  dsimp only at hraw
  rw [hscaledRadius, hinnerRadius, closedBall_volume_ratio center hradius (by positivity : 0 < ratio / 8192)] at hraw
  have herrorNonnegative : 0 ≤ hessianRmsExcess function outer := hessianRmsExcess_nonnegative _ _
  have hcomparison : 0 ≤ comparison := by dsimp [comparison, factor]; positivity
  have hfirstTerm := mul_le_mul_of_nonneg_right habsorption
    (sq_nonneg (hessianRmsExcess function outer))
  have hpower : (radius ^ exponent) ^ 2 = radius ^ (2 * exponent) := by
    rw [← Real.rpow_mul_natCast hradius.le exponent 2]
    congr 1
    ring
  have hsquared : hessianRmsExcess function inner ^ 2 ≤
      (1 / 4 : ℝ) * hessianRmsExcess function outer ^ 2 +
        comparison * radius ^ (2 * exponent) *
          (2 * sourceModulus ^ 2 + 18 * coefficientModulus ^ 2 *
            (‖hessianMean function outer‖ ^ 2 + hessianRmsExcess function outer ^ 2)) := by
    have hidentity :
        comparison * (2 * (sourceModulus * radius ^ exponent) ^ 2 +
          18 * (coefficientModulus * radius ^ exponent) ^ 2 *
            (hessianRmsExcess function outer ^ 2 + ‖hessianMean function outer‖ ^ 2)) =
        comparison * radius ^ (2 * exponent) *
          (2 * sourceModulus ^ 2 + 18 * coefficientModulus ^ 2 *
            (‖hessianMean function outer‖ ^ 2 + hessianRmsExcess function outer ^ 2)) := by
      rw [mul_pow, mul_pow, hpower]
      ring
    change hessianRmsExcess function inner ^ 2 ≤
      factor * (((ratio / 8192) ^ 3)⁻¹) * hessianRmsExcess function outer ^ 2 +
        comparison * (2 * (sourceModulus * radius ^ exponent) ^ 2 +
          18 * (coefficientModulus * radius ^ exponent) ^ 2 *
            (hessianRmsExcess function outer ^ 2 + ‖hessianMean function outer‖ ^ 2)) at hraw
    rw [hidentity] at hraw
    exact hraw.trans (add_le_add_left hfirstTerm _)
  exact CampanatoIteration.error_le_of_normalized_squared_recurrence
    (hessianRmsExcess_nonnegative function inner) herrorNonnegative (norm_nonneg _)
    hsourceModulus hcoefficientModulus hcomparison hradius hsquared

end

end JSPPenrose.CompactFlatHessian
