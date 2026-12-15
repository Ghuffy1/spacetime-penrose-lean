module

public import JSPPenrose.ConformalData
public import JSPPenrose.IntrinsicScalarCurvature

/-!
Conformal changes of intrinsic tensor contractions. The inverse-metric
formulas use an arbitrary basis of the actual tangent space, so the identities
hold at every point of the original manifold.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Module Manifold
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def metricInBasis {ι : Type*} (data : SmoothInitialData M) (point : M)
    (basis : Basis ι ℝ (SpatialTangent point)) : Matrix ι ι ℝ :=
  fun i j => data.metric.inner point (basis i) (basis j)

theorem intrinsicTrace_eq_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (data : SmoothInitialData M) (tensor : IntrinsicTensorField M) (point : M)
    (basis : Basis ι ℝ (SpatialTangent point)) :
    data.intrinsicTrace tensor point =
      ∑ i, ∑ j, (data.metricInBasis point basis)⁻¹ i j *
        tensor point (basis i) (basis j) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hgram : Matrix.gram ℝ basis = data.metricInBasis point basis := rfl
  change MetricContraction.trace (tensor point) = _
  rw [← hgram]
  exact MetricContraction.trace_eq_inverse_gram basis (tensor point)

theorem intrinsicTensorNormSq_eq_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (data : SmoothInitialData M) (tensor : IntrinsicTensorField M) (point : M)
    (basis : Basis ι ℝ (SpatialTangent point)) :
    data.intrinsicTensorNormSq tensor point =
      ∑ a, ∑ b, ∑ c, ∑ d,
        (data.metricInBasis point basis)⁻¹ a c *
        (data.metricInBasis point basis)⁻¹ b d *
        tensor point (basis a) (basis b) * tensor point (basis c) (basis d) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hgram : Matrix.gram ℝ basis = data.metricInBasis point basis := rfl
  change MetricContraction.normSq (tensor point) = _
  rw [← hgram]
  exact MetricContraction.normSq_eq_inverse_gram basis (tensor point)

theorem conformal_metricInverse_in_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M)
    (basis : Basis ι ℝ (SpatialTangent point)) :
    ((data.conformal factor hsmooth hpositive).metricInBasis point basis)⁻¹ =
      (factor point ^ 4)⁻¹ • (data.metricInBasis point basis)⁻¹ := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let originalGram := data.metricInBasis point basis
  have hgram : originalGram = Matrix.gram ℝ basis := rfl
  have hdet : IsUnit originalGram.det := by
    rw [hgram]
    exact isUnit_iff_ne_zero.mpr
      (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr basis.linearIndependent)
  let : Invertible (factor point ^ 4) := invertibleOfNonzero (pow_ne_zero _ (hpositive point).ne')
  change ((factor point ^ 4) • originalGram)⁻¹ = (factor point ^ 4)⁻¹ • originalGram⁻¹
  simpa only [invOf_eq_inv] using Matrix.inv_smul (A := originalGram) (factor point ^ 4) hdet

theorem conformal_intrinsicTrace (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (tensor : IntrinsicTensorField M) (point : M) :
    (data.conformal factor hsmooth hpositive).intrinsicTrace tensor point =
      (factor point ^ 4)⁻¹ * data.intrinsicTrace tensor point := by
  let basis := Module.finBasis ℝ (SpatialTangent point)
  rw [(data.conformal factor hsmooth hpositive).intrinsicTrace_eq_basis tensor point basis,
    data.intrinsicTrace_eq_basis tensor point basis,
    data.conformal_metricInverse_in_basis factor hsmooth hpositive point basis]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem conformal_intrinsicTensorNormSq (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (tensor : IntrinsicTensorField M) (point : M) :
    (data.conformal factor hsmooth hpositive).intrinsicTensorNormSq tensor point =
      ((factor point ^ 4)⁻¹) ^ 2 * data.intrinsicTensorNormSq tensor point := by
  let basis := Module.finBasis ℝ (SpatialTangent point)
  rw [(data.conformal factor hsmooth hpositive).intrinsicTensorNormSq_eq_basis tensor point basis,
    data.intrinsicTensorNormSq_eq_basis tensor point basis,
    data.conformal_metricInverse_in_basis factor hsmooth hpositive point basis]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

theorem conformal_trace_secondFundamentalForm (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) :
    (data.conformal factor hsmooth hpositive).intrinsicTrace
        (data.conformal factor hsmooth hpositive).secondFundamentalForm point =
      (factor point ^ 2)⁻¹ * data.intrinsicTrace data.secondFundamentalForm point := by
  rw [data.conformal_intrinsicTrace factor hsmooth hpositive]
  have htrace : data.intrinsicTrace (data.conformal factor hsmooth hpositive).secondFundamentalForm point =
      factor point ^ 2 * data.intrinsicTrace data.secondFundamentalForm point := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    exact MetricContraction.trace_smul (factor point ^ 2) (data.secondFundamentalForm point)
  rw [htrace]
  field_simp [(hpositive point).ne']

theorem conformal_normSq_secondFundamentalForm (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) :
    (data.conformal factor hsmooth hpositive).intrinsicTensorNormSq
        (data.conformal factor hsmooth hpositive).secondFundamentalForm point =
      (factor point ^ 4)⁻¹ * data.intrinsicTensorNormSq data.secondFundamentalForm point := by
  rw [data.conformal_intrinsicTensorNormSq factor hsmooth hpositive]
  have hnorm : data.intrinsicTensorNormSq (data.conformal factor hsmooth hpositive).secondFundamentalForm point =
      (factor point ^ 2) ^ 2 * data.intrinsicTensorNormSq data.secondFundamentalForm point := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    let basis := stdOrthonormalBasis ℝ (SpatialTangent point)
    rw [data.intrinsicTensorNormSq_eq_sum _ point basis,
      data.intrinsicTensorNormSq_eq_sum data.secondFundamentalForm point basis]
    change (∑ i, ∑ j, (factor point ^ 2 * data.secondFundamentalForm point (basis i) (basis j)) ^ 2) = _
    simp only [mul_pow, Finset.mul_sum]
  rw [hnorm]
  field_simp [(hpositive point).ne']

theorem conformal_traceReversed_secondFundamentalForm (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) :
    (data.conformal factor hsmooth hpositive).secondFundamentalForm point -
        (data.conformal factor hsmooth hpositive).intrinsicTrace
          (data.conformal factor hsmooth hpositive).secondFundamentalForm point •
          (data.conformal factor hsmooth hpositive).metric.inner point =
      factor point ^ 2 • (data.secondFundamentalForm point -
        data.intrinsicTrace data.secondFundamentalForm point • data.metric.inner point) := by
  ext first second
  simp only [sub_apply, smul_apply, smul_eq_mul, conformal_secondFundamentalForm,
    conformal_trace_secondFundamentalForm, conformal_metric_inner]
  field_simp [(hpositive point).ne']

theorem conformal_quadratic_constraint (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) :
    ((data.conformal factor hsmooth hpositive).intrinsicTrace
        (data.conformal factor hsmooth hpositive).secondFundamentalForm point) ^ 2 -
      (data.conformal factor hsmooth hpositive).intrinsicTensorNormSq
        (data.conformal factor hsmooth hpositive).secondFundamentalForm point =
      (factor point ^ 4)⁻¹ *
        ((data.intrinsicTrace data.secondFundamentalForm point) ^ 2 -
          data.intrinsicTensorNormSq data.secondFundamentalForm point) := by
  rw [conformal_trace_secondFundamentalForm, conformal_normSq_secondFundamentalForm]
  field_simp [(hpositive point).ne']

theorem conformal_energyDensity_decomposition (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) :
    (data.conformal factor hsmooth hpositive).intrinsicEnergyDensity point =
      (data.conformal factor hsmooth hpositive).scalarCurvature point / 2 +
        (factor point ^ 4)⁻¹ * (data.intrinsicEnergyDensity point - data.scalarCurvature point / 2) := by
  unfold intrinsicEnergyDensity
  have hquadratic := data.conformal_quadratic_constraint factor hsmooth hpositive point
  linear_combination hquadratic / 2

end

end JSPPenrose.SmoothInitialData
