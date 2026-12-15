module

public import JSPPenrose.UniformRegularizedFirstJet

/-!
The normalized regularized equation has a uniform local Hessian L2
bound. This exposes the initial energy already derived in the first-jet
argument, using only first coefficient bounds and the scalar value bound.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

theorem exists_uniform_regularized_hessian_energy (ellipticity bound : ℝ)
    (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound) :
    ∃ energy ≥ (0 : ℝ), ∀ (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
      (weight regularizer forcing function : SpatialPoint → ℝ),
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ 1 coefficient point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ 1 drift point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ 1 weight point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ 1 regularizer point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ 1 forcing point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, regularizer point ≠ 0) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ∀ vector : SpatialPoint,
        ellipticity * ‖vector‖ ^ 2 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        ‖Elliptic.matrixCLM (coefficient point) - 1‖ ≤ 1 / 6) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        ‖fderiv ℝ (fun other => Elliptic.matrixCLM (coefficient other)) point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖drift point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, |weight point| ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, |regularizer point| ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, |forcing point| ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, |function point| ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, Elliptic.nondivOperator
        (fun other => Elliptic.matrixCLM (coefficient other)) drift (fun _ => 0) function point =
          RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1 point) →
      (∫ point in closedBall (0 : SpatialPoint) (3 / 2), hessianSquare function point) ≤ energy := by
  let commonBound := 1 + bound + bound * Real.sqrt bound + bound ^ 2
  have hcommonBound : 0 ≤ commonBound := by dsimp [commonBound]; positivity
  have hboundLe : bound ≤ commonBound := by
    dsimp [commonBound]
    nlinarith [mul_nonneg hbound (Real.sqrt_nonneg bound), sq_nonneg bound]
  have hsourceDriftLe : bound * Real.sqrt bound ≤ commonBound := by
    dsimp [commonBound]
    nlinarith [sq_nonneg bound]
  have hsourceConstantLe : bound ^ 2 + bound ≤ commonBound := by
    dsimp [commonBound]
    nlinarith [mul_nonneg hbound (Real.sqrt_nonneg bound)]
  obtain ⟨gradientEnergy, _hgradientEnergy, hessianEnergy, hhessianEnergy, henergy⟩ :=
    exists_uniform_hessian_bound ellipticity commonBound hellipticity hcommonBound
  refine ⟨hessianEnergy, hhessianEnergy, ?_⟩
  intro coefficient drift weight regularizer forcing function hcoefficient hdrift hweight hregularizer
    hforcing hfunction hnonzero hcoercive hclose hoperator hoperatorDerivative hdriftBound
    hweightBound hregularizerBound hforcingBound hvalue hequation
  let source := RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1
  have hcoefficientDerivative (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ‖fderiv ℝ coefficient point‖ ≤ bound :=
    (matrix_fderiv_norm_le_operator_fderiv_norm
      ((hcoefficient point hpoint).differentiableAt one_ne_zero)).trans (hoperatorDerivative point hpoint)
  have hsourceContinuous : ContinuousOn source (closedBall (0 : SpatialPoint) 2) := by
    intro point hpoint
    exact (RegularizedNorm.weightedCoordinateSource_contDiffAt_one (hcoefficient point hpoint)
      (hweight point hpoint) (hregularizer point hpoint) (hforcing point hpoint)
      ((hfunction point hpoint).of_le (by simp))
      (fun vector => (mul_nonneg hellipticity.le (sq_nonneg _)).trans (hcoercive point hpoint vector))
      1 (by simpa only [one_mul] using hnonzero point hpoint)).continuousAt.continuousWithinAt
  have hsourceGrowth (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      |source point| ≤ commonBound * ‖gradient function point‖ + commonBound := by
    have h := regularizedSource_linear_growth coefficient weight regularizer forcing function point bound hbound
      (hoperator point hpoint)
      ((mul_nonneg hellipticity.le (sq_nonneg _)).trans (hcoercive point hpoint _))
      (hweightBound point hpoint) (hregularizerBound point hpoint) (hforcingBound point hpoint)
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hsourceDriftLe (norm_nonneg _)) hsourceConstantLe)
  have hentries (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2)
      (row column : SpatialIndex) : |coefficient point row column| ≤ commonBound := by
    have hentry : |coefficient point row column| ≤ ‖coefficient point‖ := by
      simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm (coefficient point) (i := row) (j := column)
    exact hentry.trans ((matrix_norm_le_operator_norm _).trans ((hoperator point hpoint).trans hboundLe))
  have hentryClose (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2)
      (row column : SpatialIndex) :
      |coefficient point row column - (1 : CovariantTensor) row column| ≤ 1 / 6 := by
    have hentry : |(coefficient point - 1) row column| ≤ ‖coefficient point - 1‖ := by
      calc
        |(coefficient point - 1) row column| = ‖(coefficient point - 1) row column‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ ‖coefficient point - 1‖ :=
          Matrix.norm_apply_le_norm (coefficient point - 1) (i := row) (j := column)
    have hnorm : ‖coefficient point - 1‖ ≤ ‖Elliptic.matrixCLM (coefficient point) - 1‖ := by
      simpa only [Elliptic.matrixCLM, map_sub, map_one] using matrix_norm_le_operator_norm (coefficient point - 1)
    exact hentry.trans (hnorm.trans (hclose point hpoint))
  exact (henergy coefficient drift function source hcoefficient
    (fun point hpoint => (hdrift point hpoint).continuousAt.continuousWithinAt)
    hfunction hsourceContinuous hcoercive
    (fun point hpoint => (hoperator point hpoint).trans hboundLe)
    (fun point hpoint => (hcoefficientDerivative point hpoint).trans hboundLe)
    (fun point hpoint => (hdriftBound point hpoint).trans hboundLe) hsourceGrowth
    (fun point hpoint => (hvalue point hpoint).trans hboundLe) hentries hentryClose hequation).2

end

end JSPPenrose.CompactFlatHessian
