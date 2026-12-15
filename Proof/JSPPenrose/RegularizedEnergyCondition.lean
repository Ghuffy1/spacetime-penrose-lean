module

public import JSPPenrose.ScalarEquationFlux

/-!
The tensor Hilbert-Schmidt norm controls its contraction with a gradient.
A regularized scalar equation with a dominating drift and positive forcing
therefore gives the strict energy inequality for the affine conformal family.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold

namespace MetricContraction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem norm_apply_le_sqrt_normSq (tensor : V →L[ℝ] V →L[ℝ] ℝ) (vector : V) :
    ‖tensor vector‖ ≤ Real.sqrt (normSq tensor) * ‖vector‖ := by
  let basis := stdOrthonormalBasis ℝ V
  have hcomponent (j) : tensor vector (basis j) =
      ∑ i, inner ℝ (basis i) vector * tensor (basis i) (basis j) := by
    conv_lhs => rw [← basis.sum_repr' vector]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have hrow (j) : (tensor vector (basis j)) ^ 2 ≤
      ‖vector‖ ^ 2 * ∑ i, (tensor (basis i) (basis j)) ^ 2 := by
    rw [hcomponent]
    simpa only [basis.sum_sq_inner_right vector] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i => inner ℝ (basis i) vector) (fun i => tensor (basis i) (basis j))
  have hsquare : ‖tensor vector‖ ^ 2 ≤ normSq tensor * ‖vector‖ ^ 2 := by
    rw [basis.norm_dual]
    calc
      _ ≤ ∑ j, ‖vector‖ ^ 2 * ∑ i, (tensor (basis i) (basis j)) ^ 2 :=
        Finset.sum_le_sum (fun j _ => hrow j)
      _ = normSq tensor * ‖vector‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm, ← normSq_eq_sum tensor basis]
        ring
  have hroot := Real.sq_sqrt (normSq_nonneg tensor)
  have hnonnegative := mul_nonneg (Real.sqrt_nonneg (normSq tensor)) (norm_nonneg vector)
  have hright : (Real.sqrt (normSq tensor) * ‖vector‖) ^ 2 = normSq tensor * ‖vector‖ ^ 2 := by
    rw [mul_pow, hroot]
  nlinarith [norm_nonneg (tensor vector)]

end MetricContraction

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem covectorNorm_tensor_gradient_le (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (function : M → ℝ) (point : M) :
    data.covectorNorm point (tensor point (data.gradient function point)) ≤
      Real.sqrt (data.intrinsicTensorNormSq tensor point) *
        data.tangentNorm point (data.gradient function point) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  rw [data.tangentNorm_eq_bundle_norm]
  exact MetricContraction.norm_apply_le_sqrt_normSq (tensor point) (data.gradient function point)

theorem gradientNorm_le_regularized (data : SmoothInitialData M)
    (function regularizer : M → ℝ) (point : M) :
    data.tangentNorm point (data.gradient function point) ≤
      data.regularizedGradientNorm function regularizer point := by
  have hnonnegative := data.tangentNorm_nonneg point (data.gradient function point)
  have hroot := Real.sqrt_nonneg
    (data.tangentNorm point (data.gradient function point) ^ 2 + regularizer point ^ 2)
  have hsquare := Real.sq_sqrt
    (add_nonneg (sq_nonneg (data.tangentNorm point (data.gradient function point)))
      (sq_nonneg (regularizer point)))
  change _ ≤ Real.sqrt _
  nlinarith [sq_nonneg (regularizer point)]

theorem regularized_equation_strict_laplacian_bound (data : SmoothInitialData M)
    (function drift regularizer forcing : M → ℝ)
    (hdrift : ∀ point, Real.sqrt (data.intrinsicTensorNormSq data.secondFundamentalForm point) ≤ drift point)
    (hforcing : ∀ point, 0 < forcing point)
    (hequation : ∀ point, data.laplacian function point +
      data.regularizedLaplacianSource function drift regularizer forcing point = 0)
    (point : M) :
    data.laplacian function point +
      data.covectorNorm point (data.secondFundamentalForm point (data.gradient function point)) < 0 := by
  have hnonnegative : 0 ≤ drift point := (Real.sqrt_nonneg _).trans (hdrift point)
  have hcontraction := data.covectorNorm_tensor_gradient_le data.secondFundamentalForm function point
  have hdomination := mul_le_mul_of_nonneg_right (hdrift point)
    (data.tangentNorm_nonneg point (data.gradient function point))
  have hregularized := mul_le_mul_of_nonneg_left
    (data.gradientNorm_le_regularized function regularizer point) hnonnegative
  have heq := hequation point
  unfold regularizedLaplacianSource at heq
  linarith [hforcing point]

theorem conformalPerturbation_strictDominantEnergy_of_regularized_equation (data : SmoothInitialData M)
    (function drift regularizer forcing : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (hnonnegative : ∀ point, 0 ≤ function point)
    (hdrift : ∀ point, Real.sqrt (data.intrinsicTensorNormSq data.secondFundamentalForm point) ≤ drift point)
    (hforcing : ∀ point, 0 < forcing point)
    (hequation : ∀ point, data.laplacian function point +
      data.regularizedLaplacianSource function drift regularizer forcing point = 0)
    (hdominant : data.SatisfiesDominantEnergyCondition) (parameter : ℝ) (hparameter : 0 < parameter)
    (point : M) :
    Real.sqrt ((data.conformalPerturbation function hsmooth hnonnegative parameter hparameter.le).intrinsicMomentumNormSq point) <
      (data.conformalPerturbation function hsmooth hnonnegative parameter hparameter.le).intrinsicEnergyDensity point :=
  data.conformalPerturbation_strictDominantEnergy function hsmooth hnonnegative parameter hparameter hdominant
    (data.regularized_equation_strict_laplacian_bound function drift regularizer forcing hdrift hforcing hequation) point

end SmoothInitialData

end

end JSPPenrose
