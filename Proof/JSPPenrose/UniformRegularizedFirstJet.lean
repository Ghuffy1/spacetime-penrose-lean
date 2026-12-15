module

public import JSPPenrose.UniformEnergyFirstJet

/-!
A uniform interior first-derivative bound for the actual regularized
nondivergence equation. The ellipticity and coefficient bounds determine
the constant before any coefficient field or scalar is supplied.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem regularizedSource_linear_growth
    (coefficient : TensorField) (weight regularizer forcing function : SpatialPoint → ℝ)
    (point : SpatialPoint) (bound : ℝ) (hbound : 0 ≤ bound)
    (hoperator : ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound)
    (hquadratic : 0 ≤ ⟪Elliptic.matrixCLM (coefficient point) (gradient function point),
      gradient function point⟫)
    (hweight : |weight point| ≤ bound) (hregularizer : |regularizer point| ≤ bound)
    (hforcing : |forcing point| ≤ bound) :
    |RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1 point| ≤
      (bound * Real.sqrt bound) * ‖gradient function point‖ + (bound ^ 2 + bound) := by
  let normValue := RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
    (gradient function point) (regularizer point)
  have hnorm : normValue ≤ Real.sqrt bound * ‖gradient function point‖ + bound :=
    (RegularizedNorm.metricValue_le_sqrt_bound_mul_norm_add_abs _ _ _ _ hbound hoperator hquadratic).trans
      (add_le_add_right hregularizer _)
  have hnormNonnegative : 0 ≤ normValue := Real.sqrt_nonneg _
  have hsource : |RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1 point| ≤
      |weight point| * normValue + |forcing point| := by
    simp only [RegularizedNorm.weightedCoordinateSource, one_mul]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hnormNonnegative])
  have hproduct := mul_le_mul hweight hnorm hnormNonnegative hbound
  nlinarith only [hsource, hproduct, hforcing]

theorem exists_uniform_regularized_first_derivative (ellipticity bound : ℝ)
    (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound) :
    ∃ constant ≥ (0 : ℝ), ∀ (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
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
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        ‖fderiv ℝ (fun other => Elliptic.matrixCLM (coefficient other)) point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖drift point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖fderiv ℝ drift point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, |weight point| ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖fderiv ℝ weight point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, |regularizer point| ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖fderiv ℝ regularizer point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, |forcing point| ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖fderiv ℝ forcing point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, |function point| ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, Elliptic.nondivOperator
        (fun other => Elliptic.matrixCLM (coefficient other)) drift (fun _ => 0) function point =
          RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1 point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) (1 / 2), ‖fderiv ℝ function point‖ ≤ constant) ∧
      ∀ first ∈ closedBall (0 : SpatialPoint) (1 / 2),
        ∀ last ∈ closedBall (0 : SpatialPoint) (1 / 2),
          dist (fderiv ℝ function first) (fderiv ℝ function last) ≤
            constant * dist first last ^ (1 / 2 : ℝ) := by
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
  let sourceHessian := 144 * (bound ^ 2 / Real.sqrt ellipticity) ^ 2 + 36 * bound ^ 2
  let sourceGradient := 16 * (‖RegularizedNorm.matrixOperatorMap‖ * bound ^ 2 /
    (2 * Real.sqrt ellipticity) + bound * Real.sqrt bound) ^ 2 + 4 * bound ^ 2
  let sourceConstant := 16 * (2 * bound ^ 2 + bound) ^ 2
  obtain ⟨gradientEnergy, hgradientEnergy, hessianEnergy, hhessianEnergy,
    thirdEnergy, hthirdEnergy, henergies⟩ :=
    exists_uniform_third_energy ellipticity commonBound sourceHessian sourceGradient sourceConstant
      hellipticity hcommonBound (by dsimp [sourceHessian]; positivity)
      (by dsimp [sourceGradient]; positivity) (by dsimp [sourceConstant]; positivity)
  obtain ⟨embeddingConstant, hembeddingConstant, hembedding⟩ := exists_uniform_first_derivative_of_energies
  let constant := embeddingConstant * Real.sqrt
    (1 + bound ^ 2 * volume.real (closedBall (0 : SpatialPoint) 1) +
      gradientEnergy + hessianEnergy + thirdEnergy)
  refine ⟨constant, by dsimp [constant]; positivity, ?_⟩
  intro coefficient drift weight regularizer forcing function hcoefficient hdrift hweight hregularizer
    hforcing hfunction hnonzero hcoercive hclose hoperator hoperatorDerivative hdriftBound hdriftDerivative
    hweightBound hweightDerivative hregularizerBound hregularizerDerivative hforcingBound hforcingDerivative
    hvalue hequation
  let source := RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function 1
  have hcoefficientDerivative (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ‖fderiv ℝ coefficient point‖ ≤ bound :=
    (matrix_fderiv_norm_le_operator_fderiv_norm
      ((hcoefficient point hpoint).differentiableAt one_ne_zero)).trans (hoperatorDerivative point hpoint)
  have hsourceSmooth (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ContDiffAt ℝ 1 source point :=
    RegularizedNorm.weightedCoordinateSource_contDiffAt_one (hcoefficient point hpoint)
      (hweight point hpoint) (hregularizer point hpoint) (hforcing point hpoint)
      ((hfunction point hpoint).of_le (by simp))
      (fun vector => (mul_nonneg hellipticity.le (sq_nonneg _)).trans (hcoercive point hpoint vector))
      1 (by simpa only [one_mul] using hnonzero point hpoint)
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
  have hdifferentiated (direction : SpatialIndex) (point : SpatialPoint)
      (hpoint : point ∈ closedBall (0 : SpatialPoint) (3 / 2)) :
      (differentiatedSource coefficient drift function source direction point) ^ 2 ≤
        sourceHessian * hessianSquare function point +
          sourceGradient * ‖gradient function point‖ ^ 2 + sourceConstant := by
    have hpointTwo := closedBall_subset_closedBall (by norm_num : (3 / 2 : ℝ) ≤ 2) hpoint
    exact differentiated_regularized_source_square_bound (hcoefficient point hpointTwo)
      (hweight point hpointTwo) (hregularizer point hpointTwo) (hforcing point hpointTwo)
      ((hfunction point hpointTwo).of_le (by simp)) ellipticity bound hellipticity hbound
      (hnonzero point hpointTwo) (hcoercive point hpointTwo) (hoperator point hpointTwo)
      (hcoefficientDerivative point hpointTwo) (hdriftDerivative point hpointTwo)
      (hweightBound point hpointTwo) (hweightDerivative point hpointTwo)
      (hregularizerBound point hpointTwo) (hregularizerDerivative point hpointTwo)
      (hforcingDerivative point hpointTwo) direction
  obtain ⟨hgradient, hhessian, hthird⟩ := henergies coefficient drift function source
    hcoefficient hdrift hfunction hsourceSmooth hcoercive
    (fun point hpoint => (hoperator point hpoint).trans hboundLe)
    (fun point hpoint => (hcoefficientDerivative point hpoint).trans hboundLe)
    (fun point hpoint => (hdriftBound point hpoint).trans hboundLe) hsourceGrowth
    (fun point hpoint => (hvalue point hpoint).trans hboundLe) hentries hentryClose hequation hdifferentiated
  exact hembedding function bound gradientEnergy hessianEnergy thirdEnergy hbound hgradientEnergy
    hhessianEnergy hthirdEnergy hfunction hvalue hgradient hhessian hthird

end

end JSPPenrose.CompactFlatHessian
