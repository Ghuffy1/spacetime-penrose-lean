module

public import JSPPenrose.GeometricExcessStep
public import JSPPenrose.PointwiseHessianIteration

/-!
Holder coefficient and source bounds provide the oscillations needed at
every geometric radius. The frozen matrix is the actual coefficient at
the center, and the mean recurrence comes from its exact volume ratio.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

theorem exists_pointwise_hessian_bound_of_holder_equation
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ harmonicConstant ≥ (0 : ℝ), ∃ correctionConstant ≥ (0 : ℝ),
      ∀ (ratio : ℝ), 0 < ratio → ratio < 1 / 2 →
      (4 * harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio)) *
        (((ratio / 8192) ^ 3)⁻¹) ≤ 1 / 4 →
      ∀ (coefficient : TensorField) (function source : SpatialPoint → ℝ)
      (center : SpatialPoint) {radius : ℝ}, 0 < radius →
      (∀ row column, |coefficient center row column| ≤ matrixBound) →
      (∀ row column, |coefficient center row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        ⟪Elliptic.matrixCLM (coefficient center) vector, vector⟫) →
      ‖Elliptic.matrixCLM (coefficient center)‖ ≤ matrixBound →
      (Elliptic.matrixCLM (coefficient center) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric →
      (∀ point ∈ closedBall center radius, ContDiffAt ℝ (⊤ : ℕ∞) coefficient point) →
      (∀ point ∈ closedBall center radius, ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall center radius, ContDiffAt ℝ (⊤ : ℕ∞) source point) →
      (∀ point ∈ closedBall center radius, principalValue coefficient function point = source point) →
      ∀ (coefficientModulus sourceModulus exponent : ℝ≥0), 0 < exponent →
      (∀ row column, HolderOnWith coefficientModulus exponent
        (fun point => coefficient point row column) (closedBall center radius)) →
      HolderOnWith sourceModulus exponent source (closedBall center radius) →
      let contraction := ratio / 8192
      let perturbation := Real.sqrt (18 *
        ((4 * harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) + 2) *
          correctionConstant * ((contraction ^ 3)⁻¹)))
      let coupling := 2 * (Real.sqrt ((contraction ^ 3)⁻¹) + 1)
      ‖frobeniusHessian function center‖ ≤
        (‖hessianMean function (closedBall center radius)‖ +
          coupling * hessianRmsExcess function (closedBall center radius) + sourceModulus) *
        Real.exp (coupling * perturbation * ((coefficientModulus : ℝ) + 1) *
          (radius ^ (exponent : ℝ) / (1 - contraction ^ (exponent : ℝ)))) := by
  obtain ⟨harmonicConstant, hharmonicConstant, correctionConstant, hcorrectionConstant, hstep⟩ :=
    exists_geometric_hessian_excess_step ellipticity matrixBound hellipticity hmatrixBound
  refine ⟨harmonicConstant, hharmonicConstant, correctionConstant, hcorrectionConstant, ?_⟩
  intro ratio hratio hratioSmall habsorption coefficient function source center radius hradius
    hentries hclose hcoercive hoperator hsymmetric hcoefficient hfunction hsource hequation
    coefficientModulus sourceModulus exponent hexponent hcoefficientHolder hsourceHolder
  let contraction := ratio / 8192
  let perturbation := Real.sqrt (18 *
    ((4 * harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) + 2) *
      correctionConstant * ((contraction ^ 3)⁻¹)))
  let meanGrowth := Real.sqrt ((contraction ^ 3)⁻¹)
  have hcontraction : 0 < contraction := by dsimp [contraction]; positivity
  have hcontractionOne : contraction < 1 := by dsimp [contraction]; linarith
  have hcenter : center ∈ closedBall center radius := mem_closedBall_self hradius.le
  have hradii (index : ℕ) : 0 < radius * contraction ^ index :=
    mul_pos hradius (pow_pos hcontraction _)
  have hradiiLe (index : ℕ) : radius * contraction ^ index ≤ radius := by
    have hpower : contraction ^ index ≤ 1 := pow_le_one₀ hcontraction.le hcontractionOne.le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpower hradius.le
  have hsubset (index : ℕ) : closedBall center (radius * contraction ^ index) ⊆ closedBall center radius :=
    closedBall_subset_closedBall (hradiiLe index)
  have hcoefficientOscillation (index : ℕ) (point : SpatialPoint)
      (hpoint : point ∈ closedBall center (radius * contraction ^ index)) (row column : SpatialIndex) :
      |coefficient point row column - coefficient center row column| ≤
        (coefficientModulus : ℝ) * (radius * contraction ^ index) ^ (exponent : ℝ) := by
    have h := (hcoefficientHolder row column).dist_le_of_le (hsubset index hpoint) hcenter
      (mem_closedBall.mp hpoint)
    simpa only [Real.dist_eq] using h
  have hsourceOscillation (index : ℕ) (point : SpatialPoint)
      (hpoint : point ∈ closedBall center (radius * contraction ^ index)) :
      |source point - source center| ≤
        (sourceModulus : ℝ) * (radius * contraction ^ index) ^ (exponent : ℝ) := by
    have h := hsourceHolder.dist_le_of_le (hsubset index hpoint) hcenter (mem_closedBall.mp hpoint)
    simpa only [Real.dist_eq] using h
  have herrorStep (index : ℕ) :
      hessianRmsExcess function (closedBall center (radius * contraction ^ (index + 1))) ≤
        (1 / 2 : ℝ) * hessianRmsExcess function (closedBall center (radius * contraction ^ index)) +
          perturbation * (radius * contraction ^ index) ^ (exponent : ℝ) *
            ((sourceModulus : ℝ) + (coefficientModulus : ℝ) *
              (‖hessianMean function (closedBall center (radius * contraction ^ index))‖ +
                hessianRmsExcess function (closedBall center (radius * contraction ^ index)))) := by
    have h := hstep ratio hratio hratioSmall habsorption coefficient (coefficient center) function source center
      (hradii index) hentries hclose hcoercive hoperator hsymmetric
      (fun point hpoint => hcoefficient point (hsubset index hpoint))
      (fun point hpoint => hfunction point (hsubset index hpoint))
      (fun point hpoint => hsource point (hsubset index hpoint))
      (fun point hpoint => hequation point (hsubset index hpoint))
      coefficientModulus sourceModulus exponent coefficientModulus.coe_nonneg sourceModulus.coe_nonneg
      (hcoefficientOscillation index) (hsourceOscillation index)
    dsimp only at h
    have hnext : contraction * (radius * contraction ^ index) = radius * contraction ^ (index + 1) := by
      rw [pow_succ]
      ring
    change hessianRmsExcess function (closedBall center (contraction * (radius * contraction ^ index))) ≤
      (1 / 2 : ℝ) * hessianRmsExcess function (closedBall center (radius * contraction ^ index)) +
        perturbation * (radius * contraction ^ index) ^ (exponent : ℝ) *
          ((sourceModulus : ℝ) + (coefficientModulus : ℝ) *
            (‖hessianMean function (closedBall center (radius * contraction ^ index))‖ +
              hessianRmsExcess function (closedBall center (radius * contraction ^ index)))) at h
    rwa [hnext] at h
  have hmeanStep (index : ℕ) :
      ‖hessianMean function (closedBall center (radius * contraction ^ (index + 1)))‖ ≤
        ‖hessianMean function (closedBall center (radius * contraction ^ index))‖ +
          meanGrowth * hessianRmsExcess function (closedBall center (radius * contraction ^ index)) := by
    have hmem := frobeniusHessian_memLp_of_smooth function
      (closedBall center (radius * contraction ^ index)) (isCompact_closedBall _ _)
      isClosed_closedBall.measurableSet (fun point hpoint => hfunction point (hsubset index hpoint))
    have h := hessian_mean_increment_closedBall function center (hradii index) hcontraction hcontractionOne.le hmem
    have hnext : contraction * (radius * contraction ^ index) = radius * contraction ^ (index + 1) := by
      rw [pow_succ]
      ring
    simpa only [hnext, meanGrowth] using h
  exact pointwise_hessian_of_geometric_recurrences function center radius contraction exponent
    sourceModulus coefficientModulus perturbation meanGrowth hradius hcontraction hcontractionOne
    (show 0 < (exponent : ℝ) from hexponent) sourceModulus.coe_nonneg coefficientModulus.coe_nonneg
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hfunction herrorStep hmeanStep

end

end JSPPenrose.CompactFlatHessian
