module

public import JSPPenrose.ConstantDirichletHessian
public import JSPPenrose.ConstantComparisonResidual

/-!
The actual constant-coefficient Dirichlet solution gives a smooth local
comparison for a variable-coefficient classical solution. Its correction
energy depends on the two oscillations and the original Hessian energy.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

theorem comparisonSource_contDiffAt
    (coefficient : TensorField) (matrix : CovariantTensor)
    (function source : SpatialPoint → ℝ) (center point : SpatialPoint)
    (hcoefficient : ContDiffAt ℝ (⊤ : ℕ∞) coefficient point)
    (hfunction : ContDiffAt ℝ (⊤ : ℕ∞) function point)
    (hsource : ContDiffAt ℝ (⊤ : ℕ∞) source point) :
    ContDiffAt ℝ (⊤ : ℕ∞) (comparisonSource coefficient matrix function source center) point := by
  apply (hsource.sub contDiffAt_const).add
  apply ContDiffAt.sum
  intro row _
  apply ContDiffAt.sum
  intro column _
  have hfirst : ContDiffAt ℝ (⊤ : ℕ∞) (partialD column function) point := by
    change ContDiffAt ℝ (⊤ : ℕ∞)
      (fun other => fderiv ℝ function other (EuclideanSpace.single column 1)) point
    exact (hfunction.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
  have hsecond : ContDiffAt ℝ (⊤ : ℕ∞) (partialD row (partialD column function)) point := by
    change ContDiffAt ℝ (⊤ : ℕ∞)
      (fun other => fderiv ℝ (partialD column function) other
        (EuclideanSpace.single row 1)) point
    exact (hfirst.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
  exact (((tensorEntryMap row column).contDiff.contDiffAt.comp point hcoefficient).sub
    contDiffAt_const).mul hsecond

theorem exists_uniform_constant_comparison
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ constant ≥ (0 : ℝ),
      ∀ (coefficient : TensorField) (matrix : CovariantTensor) (function source : SpatialPoint → ℝ),
      (∀ row column, |matrix row column| ≤ matrixBound) →
      (∀ row column, |matrix row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        ⟪Elliptic.matrixCLM matrix vector, vector⟫) →
      (Elliptic.matrixCLM matrix : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) coefficient point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) source point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, principalValue coefficient function point = source point) →
      ∀ coefficientOscillation sourceOscillation : ℝ,
      0 ≤ coefficientOscillation → 0 ≤ sourceOscillation →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ∀ row column,
        |coefficient point row column - matrix row column| ≤ coefficientOscillation) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        |source point - source 0| ≤ sourceOscillation) →
      ∃ correction : SpatialPoint → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) correction (ball (0 : SpatialPoint) (1 / 256)) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (fun point => function point - correction point)
          (ball (0 : SpatialPoint) (1 / 256)) ∧
        (∀ point ∈ ball (0 : SpatialPoint) (1 / 256),
          principalValue (fun _ => matrix) (fun other => function other - correction other) point = source 0) ∧
        (∫ point in closedBall (0 : SpatialPoint) (1 / 2048), hessianSquare correction point) ≤
          constant * (2 * sourceOscillation ^ 2 * volume.real (closedBall (0 : SpatialPoint) 2) +
            18 * coefficientOscillation ^ 2 *
              (∫ point in closedBall (0 : SpatialPoint) 2, hessianSquare function point)) := by
  obtain ⟨constant, hconstant, hcomparison⟩ :=
    exists_uniform_constant_dirichlet_hessian ellipticity matrixBound hellipticity hmatrixBound
  refine ⟨constant, hconstant, ?_⟩
  intro coefficient matrix function source hentries hclose hcoercive hsymmetric
    hcoefficient hfunction hsource hequation coefficientOscillation sourceOscillation
    hcoefficientOscillation hsourceOscillation hcoefficientBound hsourceBound
  let datum := comparisonSource coefficient matrix function source 0
  have hdatum (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ContDiffAt ℝ (⊤ : ℕ∞) datum point :=
    comparisonSource_contDiffAt coefficient matrix function source 0 point
      (hcoefficient point hpoint) (hfunction point hpoint) (hsource point hpoint)
  obtain ⟨correction, hcorrection, hcorrectionEquation, hcorrectionEnergy⟩ :=
    hcomparison matrix datum hentries hclose hcoercive hsymmetric hdatum
  have hsmallSubset : ball (0 : SpatialPoint) (1 / 256) ⊆ closedBall (0 : SpatialPoint) 2 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hfunctionOn : ContDiffOn ℝ (⊤ : ℕ∞) function (ball (0 : SpatialPoint) (1 / 256)) :=
    fun point hpoint => (hfunction point (hsmallSubset hpoint)).contDiffWithinAt
  have hdifference : ContDiffOn ℝ (⊤ : ℕ∞) (fun point => function point - correction point)
      (ball (0 : SpatialPoint) (1 / 256)) :=
    hfunctionOn.sub hcorrection
  have hdifferenceEquation (point : SpatialPoint) (hpoint : point ∈ ball (0 : SpatialPoint) (1 / 256)) :
      principalValue (fun _ => matrix) (fun other => function other - correction other) point = source 0 :=
    constant_comparison_difference_equation coefficient matrix function correction source 0 point
      ((hfunction point (hsmallSubset hpoint)).of_le (by simp))
      ((hcorrection.contDiffAt (isOpen_ball.mem_nhds hpoint)).of_le (by simp))
      (hequation point (hsmallSubset hpoint)) (hcorrectionEquation point hpoint)
  have hdatumBound := comparisonSource_integral_bound coefficient matrix function source 0
    (closedBall (0 : SpatialPoint) 2) (isCompact_closedBall _ _) isClosed_closedBall.measurableSet
    (fun point hpoint => (hcoefficient point hpoint).continuousAt.continuousWithinAt)
    (fun point hpoint => (hsource point hpoint).continuousAt.continuousWithinAt)
    hfunction coefficientOscillation sourceOscillation hcoefficientOscillation hsourceOscillation
    hcoefficientBound hsourceBound
  have hdatumSquare : ContinuousOn (fun point => datum point ^ 2) (closedBall (0 : SpatialPoint) 2) :=
    fun point hpoint => ((hdatum point hpoint).continuousAt.pow 2).continuousWithinAt
  have hopenBound : (∫ point in ball (0 : SpatialPoint) 2, datum point ^ 2) ≤
      ∫ point in closedBall (0 : SpatialPoint) 2, datum point ^ 2 :=
    setIntegral_mono_set (hdatumSquare.integrableOn_compact (isCompact_closedBall _ _))
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun point hpoint =>
        (ball_subset_closedBall : ball (0 : SpatialPoint) 2 ⊆ closedBall (0 : SpatialPoint) 2) hpoint)
  exact ⟨correction, hcorrection, hdifference, hdifferenceEquation,
    hcorrectionEnergy.trans (mul_le_mul_of_nonneg_left (hopenBound.trans hdatumBound) hconstant)⟩

end

end JSPPenrose.CompactFlatHessian
