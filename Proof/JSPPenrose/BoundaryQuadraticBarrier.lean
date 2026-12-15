module

public import JSPPenrose.ScalarProductRules
public import JSPPenrose.BoundaryNeumannLift

/-!
A quadratic correction of the normalized boundary function gives a
strict supersolution near the compact boundary. Its boundary value is
one and its inward normal derivative is minus one.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def boundaryQuadraticBarrier (height : M → ℝ) (coefficient : ℝ) (point : M) : ℝ :=
  1 - height point - coefficient * height point ^ 2

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem boundaryQuadraticBarrier_smooth (height : M → ℝ) (coefficient : ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ height) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (boundaryQuadraticBarrier height coefficient) :=
  (contMDiff_const.sub hsmooth).sub (contMDiff_const.mul (hsmooth.pow 2))

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem boundaryQuadraticBarrier_of_zero (height : M → ℝ) (coefficient : ℝ)
    (point : M) (hzero : height point = 0) :
    boundaryQuadraticBarrier height coefficient point = 1 := by
  simp only [boundaryQuadraticBarrier, hzero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, sub_zero]

namespace SmoothInitialData

theorem gradient_boundaryQuadraticBarrier_of_zero (data : SmoothInitialData M)
    (height : M → ℝ) (coefficient : ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ height)
    (point : M) (hzero : height point = 0) :
    data.gradient (boundaryQuadraticBarrier height coefficient) point = -data.gradient height point := by
  have hfirst : data.gradient (fun x => 1 - height x) point = -data.gradient height point := by
    simpa only [neg_one_mul, neg_one_smul, sub_eq_add_neg] using
      data.gradient_affine (hsmooth.mdifferentiableAt (by simp)) 1 (-1)
  have hsquare : data.gradient (fun x => height x ^ 2) point = 0 := by
    rw [data.gradient_square height point (hsmooth.mdifferentiableAt (by simp)), hzero, mul_zero, zero_smul]
  have hsecond : data.gradient (fun x => coefficient * height x ^ 2) point = 0 := by
    simpa only [zero_add, hsquare, smul_zero] using
      data.gradient_affine (point := point) ((hsmooth.pow 2).mdifferentiableAt (by simp)) 0 coefficient
  change data.gradient (fun x => (1 - height x) - coefficient * height x ^ 2) point = _
  rw [data.gradient_sub (fun x => 1 - height x) (fun x => coefficient * height x ^ 2)
    (contMDiff_const.sub hsmooth) (contMDiff_const.mul (hsmooth.pow 2)) point,
    hfirst, hsecond, sub_zero]

theorem laplacian_boundaryQuadraticBarrier_of_zero (data : SmoothInitialData M)
    (height : M → ℝ) (coefficient : ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ height)
    (point : M) (hzero : height point = 0) :
    data.laplacian (boundaryQuadraticBarrier height coefficient) point =
      -data.laplacian height point - 2 * coefficient * data.tangentNorm point (data.gradient height point) ^ 2 := by
  have hfirst : data.laplacian (fun x => 1 - height x) point = -data.laplacian height point := by
    simpa only [neg_one_mul, sub_eq_add_neg] using data.laplacian_affine height hsmooth 1 (-1) point
  have hsecond : data.laplacian (fun x => coefficient * height x ^ 2) point =
      coefficient * (2 * data.tangentNorm point (data.gradient height point) ^ 2) := by
    simpa only [zero_add, data.laplacian_square_of_zero height hsmooth point hzero] using
      data.laplacian_affine (fun x => height x ^ 2) (hsmooth.pow 2) 0 coefficient point
  change data.laplacian (fun x => (1 - height x) - coefficient * height x ^ 2) point = _
  rw [data.laplacian_sub (fun x => 1 - height x) (fun x => coefficient * height x ^ 2)
    (contMDiff_const.sub hsmooth) (contMDiff_const.mul (hsmooth.pow 2)) point,
    hfirst, hsecond]
  ring

theorem inwardDerivative_boundaryQuadraticBarrier (data : SmoothInitialData M)
    (height : M → ℝ) (coefficient : ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ height)
    (point : BoundaryPoint M) (hzero : height point.val = 0)
    (hderivative : mvfderiv (I := 𝓡∂ 3) height point.val (data.boundaryUnitNormal.value point) = 1) :
    mvfderiv (I := 𝓡∂ 3) (boundaryQuadraticBarrier height coefficient) point.val
      (data.boundaryUnitNormal.value point) = -1 := by
  rw [← data.gradient_pairing, data.gradient_boundaryQuadraticBarrier_of_zero height coefficient hsmooth _ hzero]
  simp only [map_neg, neg_apply, data.gradient_pairing, hderivative]

theorem one_le_gradientNorm_sq_of_boundary_derivative (data : SmoothInitialData M)
    (height : M → ℝ) (point : BoundaryPoint M)
    (hderivative : mvfderiv (I := 𝓡∂ 3) height point.val (data.boundaryUnitNormal.value point) = 1) :
    1 ≤ data.tangentNorm point.val (data.gradient height point.val) ^ 2 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hnormalSquare : data.tangentNorm point.val (data.boundaryUnitNormal.value point) ^ 2 = 1 := by
    rw [data.tangentNorm_sq]
    exact (data.boundaryUnitNormal.isUnitNormal point).1
  have hnormal : data.tangentNorm point.val (data.boundaryUnitNormal.value point) = 1 := by
    nlinarith [data.tangentNorm_nonneg point.val (data.boundaryUnitNormal.value point)]
  have hbound : ‖data.metric.inner point.val (data.gradient height point.val)
      (data.boundaryUnitNormal.value point)‖ ≤
      data.tangentNorm point.val (data.gradient height point.val) *
        data.tangentNorm point.val (data.boundaryUnitNormal.value point) := by
    rw [data.tangentNorm_eq_bundle_norm, data.tangentNorm_eq_bundle_norm]
    change ‖inner ℝ (data.gradient height point.val) (data.boundaryUnitNormal.value point)‖ ≤ _
    exact norm_inner_le_norm (𝕜 := ℝ) (data.gradient height point.val) (data.boundaryUnitNormal.value point)
  rw [data.gradient_pairing, hderivative, norm_one, hnormal, mul_one] at hbound
  nlinarith [data.tangentNorm_nonneg point.val (data.gradient height point.val)]

end SmoothInitialData

namespace ScalarEquationCoefficients

variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem regularizedOperator_continuous (coefficients : ScalarEquationCoefficients endChart data)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    Continuous (fun point => data.laplacian function point +
      data.regularizedLaplacianSource function coefficients.drift coefficients.regularizer
        coefficients.forcing point) := by
  have hlaplacian : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.laplacian function) :=
    fun point => data.laplacian_smoothAt hsmooth.contMDiffAt
  exact hlaplacian.continuous.add
    (data.regularizedLaplacianSource_continuous function coefficients.drift coefficients.regularizer
      coefficients.forcing hsmooth coefficients.drift_smooth.continuous
      coefficients.regularizer_smooth.continuous coefficients.forcing_smooth.continuous)

theorem boundaryQuadratic_operator_of_zero (coefficients : ScalarEquationCoefficients endChart data)
    (height : M → ℝ) (coefficient : ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ height)
    (point : M) (hzero : height point = 0) :
    data.laplacian (boundaryQuadraticBarrier height coefficient) point +
        data.regularizedLaplacianSource (boundaryQuadraticBarrier height coefficient)
          coefficients.drift coefficients.regularizer coefficients.forcing point =
      (data.laplacian (fun x => 1 - height x) point +
        data.regularizedLaplacianSource (fun x => 1 - height x)
          coefficients.drift coefficients.regularizer coefficients.forcing point) -
        2 * coefficient * data.tangentNorm point (data.gradient height point) ^ 2 := by
  have hbase : data.gradient (fun x => 1 - height x) point = -data.gradient height point := by
    simpa only [neg_one_mul, neg_one_smul, sub_eq_add_neg] using
      data.gradient_affine (hsmooth.mdifferentiableAt (by simp)) 1 (-1)
  have hsource : data.regularizedLaplacianSource (boundaryQuadraticBarrier height coefficient)
      coefficients.drift coefficients.regularizer coefficients.forcing point =
      data.regularizedLaplacianSource (fun x => 1 - height x)
        coefficients.drift coefficients.regularizer coefficients.forcing point := by
    simp only [SmoothInitialData.regularizedLaplacianSource, SmoothInitialData.regularizedGradientNorm,
      data.gradient_boundaryQuadraticBarrier_of_zero height coefficient hsmooth point hzero, hbase]
  have hlaplacian : data.laplacian (fun x => 1 - height x) point = -data.laplacian height point := by
    simpa only [neg_one_mul, sub_eq_add_neg] using data.laplacian_affine height hsmooth 1 (-1) point
  rw [hsource, data.laplacian_boundaryQuadraticBarrier_of_zero height coefficient hsmooth point hzero,
    hlaplacian]
  ring

theorem exists_local_boundary_supersolution [T2Space M]
    (coefficients : ScalarEquationCoefficients endChart data) :
    ∃ barrier : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ barrier ∧
      (∀ point : BoundaryPoint M, barrier point.val = 1 ∧
        mvfderiv (I := 𝓡∂ 3) barrier point.val (data.boundaryUnitNormal.value point) = -1) ∧
      ∃ neighborhood : Set M, IsOpen neighborhood ∧ (𝓡∂ 3).boundary M ⊆ neighborhood ∧
        ∀ point ∈ neighborhood, 0 < barrier point ∧
          data.laplacian barrier point + data.regularizedLaplacianSource barrier
            coefficients.drift coefficients.regularizer coefficients.forcing point < 0 := by
  obtain ⟨height, hheightSmooth, _, _, hheightBoundary, hheightDerivative⟩ :=
    data.exists_compact_normalized_boundary_function endChart
  let base : M → ℝ := fun point => 1 - height point
  have hbaseSmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ base := contMDiff_const.sub hheightSmooth
  let residual : M → ℝ := fun point => data.laplacian base point +
    data.regularizedLaplacianSource base coefficients.drift coefficients.regularizer coefficients.forcing point
  have hresidualContinuous : Continuous residual := coefficients.regularizedOperator_continuous base hbaseSmooth
  obtain ⟨upper, hupper⟩ := (data.compact_boundary.image hresidualContinuous).bddAbove
  let coefficient := max upper 0 + 1
  have hcoefficient : 0 < coefficient := by dsimp [coefficient]; positivity
  let barrier := boundaryQuadraticBarrier height coefficient
  have hbarrierSmooth := boundaryQuadraticBarrier_smooth height coefficient hheightSmooth
  have hboundary (point : BoundaryPoint M) : barrier point.val = 1 ∧
      mvfderiv (I := 𝓡∂ 3) barrier point.val (data.boundaryUnitNormal.value point) = -1 :=
    ⟨boundaryQuadraticBarrier_of_zero height coefficient _ (hheightBoundary point),
      data.inwardDerivative_boundaryQuadraticBarrier height coefficient hheightSmooth point
        (hheightBoundary point) (hheightDerivative point)⟩
  have hnegative (point : BoundaryPoint M) : data.laplacian barrier point +
      data.regularizedLaplacianSource barrier coefficients.drift coefficients.regularizer coefficients.forcing point < 0 := by
    rw [coefficients.boundaryQuadratic_operator_of_zero height coefficient hheightSmooth _ (hheightBoundary point)]
    have hbound : residual point.val ≤ upper := hupper ⟨point.val, point.property, rfl⟩
    have hnorm := data.one_le_gradientNorm_sq_of_boundary_derivative height point (hheightDerivative point)
    change residual point.val - 2 * coefficient * data.tangentNorm point.val (data.gradient height point.val) ^ 2 < 0
    have hupperCoefficient : upper < coefficient := by
      dsimp [coefficient]
      linarith [le_max_left upper 0]
    nlinarith
  let neighborhood : Set M := {point | 0 < barrier point} ∩
    {point | data.laplacian barrier point + data.regularizedLaplacianSource barrier
      coefficients.drift coefficients.regularizer coefficients.forcing point < 0}
  refine ⟨barrier, hbarrierSmooth, hboundary, neighborhood, ?_, ?_, fun _ hpoint => hpoint⟩
  · exact (isOpen_lt continuous_const hbarrierSmooth.continuous).inter
      (isOpen_lt (coefficients.regularizedOperator_continuous barrier hbarrierSmooth) continuous_const)
  · intro point hpoint
    refine ⟨?_, hnegative ⟨point, hpoint⟩⟩
    change 0 < barrier point
    rw [(hboundary ⟨point, hpoint⟩).1]
    norm_num

end ScalarEquationCoefficients

end

end JSPPenrose
