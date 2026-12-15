module

public import JSPPenrose.HolderToExcessRecurrence
public import JSPPenrose.CampanatoRatioChoice
public import JSPPenrose.HessianInitialEnergy

/-!
A uniform pointwise Hessian estimate for a smooth nondivergence equation
with Holder coefficients near the identity. The constant is fixed before
the coefficient field, scalar, source, and center. Only the Holder moduli
and the initial L2 Hessian energy enter the bound.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

theorem exists_uniform_holder_hessian_bound
    (ellipticity matrixBound radius energyBound : ℝ)
    (coefficientModulus sourceModulus exponent : ℝ≥0)
    (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound)
    (hradius : 0 < radius) (henergyBound : 0 ≤ energyBound) (hexponent : 0 < exponent) :
    ∃ constant ≥ (0 : ℝ),
      ∀ (coefficient : TensorField) (function source : SpatialPoint → ℝ) (center : SpatialPoint),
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
      (∀ row column, HolderOnWith coefficientModulus exponent
        (fun point => coefficient point row column) (closedBall center radius)) →
      HolderOnWith sourceModulus exponent source (closedBall center radius) →
      (∫ point in closedBall center radius, hessianSquare function point) ≤
        energyBound * volume.real (closedBall center radius) →
      ‖frobeniusHessian function center‖ ≤ constant := by
  obtain ⟨harmonicConstant, hharmonicConstant, correctionConstant, hcorrectionConstant, hpointwise⟩ :=
    exists_pointwise_hessian_bound_of_holder_equation ellipticity matrixBound hellipticity hmatrixBound
  let ratio := campanatoRatio harmonicConstant
  let contraction := ratio / 8192
  let perturbation := Real.sqrt (18 *
    ((4 * harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) + 2) *
      correctionConstant * ((contraction ^ 3)⁻¹)))
  let coupling := 2 * (Real.sqrt ((contraction ^ 3)⁻¹) + 1)
  let multiplier := Real.exp (coupling * perturbation * ((coefficientModulus : ℝ) + 1) *
    (radius ^ (exponent : ℝ) / (1 - contraction ^ (exponent : ℝ))))
  let constant := ((1 + coupling) * Real.sqrt energyBound + sourceModulus) * multiplier
  have hcoupling : 0 ≤ coupling := by dsimp [coupling]; positivity
  have hconstant : 0 ≤ constant := by dsimp [constant, multiplier]; positivity
  refine ⟨constant, hconstant, ?_⟩
  intro coefficient function source center hentries hclose hcoercive hoperator hsymmetric
    hcoefficient hfunction hsource hequation hcoefficientHolder hsourceHolder henergy
  have hbound := hpointwise ratio (campanatoRatio_positive harmonicConstant hharmonicConstant)
    (campanatoRatio_lt_half harmonicConstant hharmonicConstant)
    (campanatoRatio_absorption harmonicConstant hharmonicConstant)
    coefficient function source center hradius hentries hclose hcoercive hoperator hsymmetric
    hcoefficient hfunction hsource hequation coefficientModulus sourceModulus exponent hexponent
    hcoefficientHolder hsourceHolder
  dsimp only at hbound
  let region := closedBall center radius
  let : IsFiniteMeasure (volume.restrict region) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  have hmem := frobeniusHessian_memLp_of_smooth function region (isCompact_closedBall _ _)
    isClosed_closedBall.measurableSet hfunction
  have hinitial := hessian_initial_coupled_bound function region
    (closedBall_real_volume_positive center hradius) hmem energyBound coupling sourceModulus hcoupling henergy
  have hmultiplier : 0 ≤ multiplier := Real.exp_nonneg
    (coupling * perturbation * ((coefficientModulus : ℝ) + 1) *
      (radius ^ (exponent : ℝ) / (1 - contraction ^ (exponent : ℝ))))
  have hscaled := mul_le_mul_of_nonneg_right hinitial hmultiplier
  apply hbound.trans
  simpa only [constant, multiplier, coupling, perturbation, contraction, region] using hscaled

end

end JSPPenrose.CompactFlatHessian
