module

public import JSPPenrose.IntrinsicContractions
public import JSPPenrose.IntrinsicMomentum
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
The inverse-metric coordinate formulas for intrinsic contractions. The coordinate basis
is obtained from the differential of each actual smooth chart.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle Module Matrix
open scoped BigOperators Manifold ContDiff

namespace MetricContraction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ V] in
theorem basis_repr_eq_inverse_gram (basis : Basis ι ℝ V) (v : V) :
    (fun i => basis.repr v i) =
      (Matrix.gram ℝ basis)⁻¹ *ᵥ (fun i => inner ℝ v (basis i)) := by
  have hcomponents : (fun i => inner ℝ v (basis i)) =
      Matrix.gram ℝ basis *ᵥ (fun i => basis.repr v i) := by
    funext i
    conv_lhs => rw [← basis.sum_repr v]
    simp only [sum_inner, real_inner_smul_left, Matrix.mulVec, dotProduct,
      Matrix.gram_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (basis j) (basis i)]
    ring
  have hdet : IsUnit (Matrix.gram ℝ basis).det :=
    isUnit_iff_ne_zero.mpr
      (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr basis.linearIndependent)
  rw [hcomponents, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

omit [FiniteDimensional ℝ V] in
theorem linearMap_trace_eq_inverse_gram (basis : Basis ι ℝ V) (operator : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V operator =
      ∑ i, ∑ j, (Matrix.gram ℝ basis)⁻¹ i j * inner ℝ (operator (basis i)) (basis j) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ basis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  change (∑ i, basis.repr (operator (basis i)) i) = _
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (basis_repr_eq_inverse_gram basis (operator (basis i))) i

theorem trace_eq_inverse_gram (basis : Basis ι ℝ V)
    (tensor : V →L[ℝ] V →L[ℝ] ℝ) :
    trace tensor =
      ∑ i, ∑ j, (Matrix.gram ℝ basis)⁻¹ i j * tensor (basis i) (basis j) := by
  rw [trace, linearMap_trace_eq_inverse_gram basis]
  simp only [ContinuousLinearMap.coe_coe, raiseIndex_inner]

omit [FiniteDimensional ℝ V] in
theorem inner_eq_inverse_gram (basis : Basis ι ℝ V) (v w : V) :
    inner ℝ v w = ∑ i, ∑ j,
      (Matrix.gram ℝ basis)⁻¹ i j * inner ℝ v (basis i) * inner ℝ w (basis j) := by
  calc
    inner ℝ v w = ∑ i, basis.repr w i * inner ℝ v (basis i) := by
      conv_lhs => rw [← basis.sum_repr w]
      simp only [inner_sum, real_inner_smul_right]
    _ = _ := by
      simp_rw [congrFun (basis_repr_eq_inverse_gram basis w), Matrix.mulVec,
        dotProduct, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem normSq_eq_inverse_gram (basis : Basis ι ℝ V)
    (tensor : V →L[ℝ] V →L[ℝ] ℝ) :
    normSq tensor = ∑ a, ∑ b, ∑ c, ∑ d,
      (Matrix.gram ℝ basis)⁻¹ a c * (Matrix.gram ℝ basis)⁻¹ b d *
        tensor (basis a) (basis b) * tensor (basis c) (basis d) := by
  rw [normSq, linearMap_trace_eq_inverse_gram basis]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]
  have hpair (a c : ι) : inner ℝ (raiseIndex tensor (basis a)) (raiseIndex tensor (basis c)) =
      ∑ b, ∑ d, (Matrix.gram ℝ basis)⁻¹ b d * tensor (basis a) (basis b) *
        tensor (basis c) (basis d) := by
    simpa only [raiseIndex_inner] using
      inner_eq_inverse_gram basis (raiseIndex tensor (basis a)) (raiseIndex tensor (basis c))
  simp_rw [hpair, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem dualNormSq_eq_inverse_gram (basis : Basis ι ℝ V) (covector : V →L[ℝ] ℝ) :
    ‖covector‖ ^ 2 = ∑ i, ∑ j,
      (Matrix.gram ℝ basis)⁻¹ i j * covector (basis i) * covector (basis j) := by
  rw [← (InnerProductSpace.toDual ℝ V).symm.norm_map covector,
    ← real_inner_self_eq_norm_sq, inner_eq_inverse_gram basis]
  simp only [InnerProductSpace.toDual_symm_apply]

end MetricContraction

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def inverseDifferentialEquiv (coordinateChart : SmoothCoordinateChart M) {x : SpatialPoint}
    (hx : x ∈ coordinateChart.chart.target) :
    SpatialPoint ≃ₗ[ℝ] SpatialTangent (coordinateChart.chart.symm x) :=
  (coordinateChart.chart_differentiable.symm.mfderiv
    (by simpa only [OpenPartialHomeomorph.symm_source] using hx)).toLinearEquiv

def coordinateBasis (coordinateChart : SmoothCoordinateChart M) {x : SpatialPoint}
    (hx : x ∈ coordinateChart.chart.target) :
    Basis SpatialIndex ℝ (SpatialTangent (coordinateChart.chart.symm x)) :=
  (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis.map
    (coordinateChart.inverseDifferentialEquiv hx)

@[simp] theorem coordinateBasis_apply (coordinateChart : SmoothCoordinateChart M) {x : SpatialPoint}
    (hx : x ∈ coordinateChart.chart.target) (i : SpatialIndex) :
    coordinateChart.coordinateBasis hx i = coordinateChart.inverseDifferential x (spatialDirection i) := by
  rw [coordinateBasis, Module.Basis.map_apply]
  change coordinateChart.inverseDifferential x ((EuclideanSpace.basisFun SpatialIndex ℝ).toBasis i) = _
  simp [spatialDirection, EuclideanSpace.basisFun_apply]

theorem gram_coordinateBasis (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    Matrix.gram ℝ (coordinateChart.coordinateBasis hx) = coordinateChart.metricInCoordinates data x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  ext i j
  simp only [Matrix.gram_apply, coordinateBasis_apply]
  rfl

def tensorComponents (coordinateChart : SmoothCoordinateChart M) (tensor : IntrinsicTensorField M) :
    TensorField :=
  fun x i j => tensor (coordinateChart.chart.symm x)
    (coordinateChart.inverseDifferential x (spatialDirection i))
    (coordinateChart.inverseDifferential x (spatialDirection j))

@[simp] theorem tensorComponents_secondFundamentalForm (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) :
    coordinateChart.tensorComponents data.secondFundamentalForm = coordinateChart.tensorInCoordinates data := rfl

theorem intrinsicTrace_eq_coordinates (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (tensor : IntrinsicTensorField M)
    {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    data.intrinsicTrace tensor (coordinateChart.chart.symm x) =
      tensorTrace (coordinateChart.metricInCoordinates data) (coordinateChart.tensorComponents tensor) x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  have h := MetricContraction.trace_eq_inverse_gram (coordinateChart.coordinateBasis hx)
    (tensor (coordinateChart.chart.symm x))
  simpa only [SmoothInitialData.intrinsicTrace, coordinateChart.gram_coordinateBasis data hx, coordinateBasis_apply,
    tensorComponents, tensorTrace] using h

theorem intrinsicTensorNormSq_eq_coordinates (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (tensor : IntrinsicTensorField M)
    {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    data.intrinsicTensorNormSq tensor (coordinateChart.chart.symm x) =
      tensorNormSq (coordinateChart.metricInCoordinates data) (coordinateChart.tensorComponents tensor) x := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  have h := MetricContraction.normSq_eq_inverse_gram (coordinateChart.coordinateBasis hx)
    (tensor (coordinateChart.chart.symm x))
  simpa only [SmoothInitialData.intrinsicTensorNormSq, coordinateChart.gram_coordinateBasis data hx, coordinateBasis_apply,
    tensorComponents, tensorNormSq] using h

theorem intrinsicDivergence_eq_coordinateBasis (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target)
    (w : SpatialTangent (coordinateChart.chart.symm x)) :
    data.intrinsicDivergence (coordinateChart.chart.symm x) w =
      ∑ a, ∑ b, (coordinateChart.metricInCoordinates data x)⁻¹ a b *
        data.secondFundamentalDerivative (coordinateChart.chart.symm x)
          (coordinateChart.coordinateBasis hx a) (coordinateChart.coordinateBasis hx b) w := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  change MetricContraction.trace _ = _
  rw [MetricContraction.trace_eq_inverse_gram (coordinateChart.coordinateBasis hx),
    coordinateChart.gram_coordinateBasis data hx]
  rfl

theorem intrinsicMomentumNormSq_eq_coordinateBasis (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    data.intrinsicMomentumNormSq (coordinateChart.chart.symm x) =
      ∑ a, ∑ b, (coordinateChart.metricInCoordinates data x)⁻¹ a b *
        data.momentumCovector (coordinateChart.chart.symm x) (coordinateChart.coordinateBasis hx a) *
        data.momentumCovector (coordinateChart.chart.symm x) (coordinateChart.coordinateBasis hx b) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  change ‖data.momentumCovector (coordinateChart.chart.symm x)‖ ^ 2 = _
  rw [MetricContraction.dualNormSq_eq_inverse_gram (coordinateChart.coordinateBasis hx),
    coordinateChart.gram_coordinateBasis data hx]

end SmoothCoordinateChart

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def inverseDifferentialEquiv (endChart : AsymptoticEnd M) {x : SpatialPoint}
    (hx : x ∈ endChart.chart.target) :
    SpatialPoint ≃ₗ[ℝ] SpatialTangent (endChart.chart.symm x) :=
  SmoothCoordinateChart.inverseDifferentialEquiv
    (coordinateChart := endChart.toSmoothCoordinateChart) (x := x) (hx := hx)

def coordinateBasis (endChart : AsymptoticEnd M) {x : SpatialPoint}
    (hx : x ∈ endChart.chart.target) :
    Basis SpatialIndex ℝ (SpatialTangent (endChart.chart.symm x)) :=
  SmoothCoordinateChart.coordinateBasis (coordinateChart := endChart.toSmoothCoordinateChart)
    (x := x) (hx := hx)

@[simp] theorem coordinateBasis_apply (endChart : AsymptoticEnd M) {x : SpatialPoint}
    (hx : x ∈ endChart.chart.target) (i : SpatialIndex) :
    endChart.coordinateBasis hx i = endChart.inverseDifferential x (spatialDirection i) :=
  SmoothCoordinateChart.coordinateBasis_apply (coordinateChart := endChart.toSmoothCoordinateChart)
    (x := x) (hx := hx) (i := i)

theorem gram_coordinateBasis (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    Matrix.gram ℝ (endChart.coordinateBasis hx) = endChart.metricInCoordinates data x :=
  SmoothCoordinateChart.gram_coordinateBasis (coordinateChart := endChart.toSmoothCoordinateChart)
    (data := data) (x := x) (hx := hx)

def tensorComponents (endChart : AsymptoticEnd M) (tensor : IntrinsicTensorField M) :
    TensorField :=
  SmoothCoordinateChart.tensorComponents (coordinateChart := endChart.toSmoothCoordinateChart)
    (tensor := tensor)

@[simp] theorem tensorComponents_secondFundamentalForm (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) :
    endChart.tensorComponents data.secondFundamentalForm = endChart.tensorInCoordinates data :=
  SmoothCoordinateChart.tensorComponents_secondFundamentalForm
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data)

theorem intrinsicTrace_eq_coordinates (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (tensor : IntrinsicTensorField M)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    data.intrinsicTrace tensor (endChart.chart.symm x) =
      tensorTrace (endChart.metricInCoordinates data) (endChart.tensorComponents tensor) x :=
  SmoothCoordinateChart.intrinsicTrace_eq_coordinates
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data) (tensor := tensor) (x := x)
    (hx := hx)

theorem intrinsicTensorNormSq_eq_coordinates (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (tensor : IntrinsicTensorField M)
    {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    data.intrinsicTensorNormSq tensor (endChart.chart.symm x) =
      tensorNormSq (endChart.metricInCoordinates data) (endChart.tensorComponents tensor) x :=
  SmoothCoordinateChart.intrinsicTensorNormSq_eq_coordinates
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data) (tensor := tensor) (x := x)
    (hx := hx)

theorem intrinsicDivergence_eq_coordinateBasis (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ endChart.chart.target)
    (w : SpatialTangent (endChart.chart.symm x)) :
    data.intrinsicDivergence (endChart.chart.symm x) w =
      ∑ a, ∑ b, (endChart.metricInCoordinates data x)⁻¹ a b *
        data.secondFundamentalDerivative (endChart.chart.symm x)
          (endChart.coordinateBasis hx a) (endChart.coordinateBasis hx b) w :=
  SmoothCoordinateChart.intrinsicDivergence_eq_coordinateBasis
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data) (x := x) (hx := hx)
    (w := w)

theorem intrinsicMomentumNormSq_eq_coordinateBasis (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    data.intrinsicMomentumNormSq (endChart.chart.symm x) =
      ∑ a, ∑ b, (endChart.metricInCoordinates data x)⁻¹ a b *
        data.momentumCovector (endChart.chart.symm x) (endChart.coordinateBasis hx a) *
        data.momentumCovector (endChart.chart.symm x) (endChart.coordinateBasis hx b) :=
  SmoothCoordinateChart.intrinsicMomentumNormSq_eq_coordinateBasis
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data) (x := x) (hx := hx)

end AsymptoticEnd


end

end JSPPenrose
