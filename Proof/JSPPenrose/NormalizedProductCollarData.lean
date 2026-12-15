module

public import JSPPenrose.CollarTimeScaling

/-!
Actual compact product-collar data in time coordinates normalized at the
initial leaf. The lapse can vary with both the leaf point and time.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

def initialLapseScaling (lapse : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hpositive : ∀ point, lapse point ≠ 0) : (S × ℝ) ≃ₘ⟮model, model⟯ (S × ℝ) :=
  timeScaling (fun point => (lapse (point, 0))⁻¹)
    ((hlapse.comp (contMDiff_id.prodMk contMDiff_const)).inv₀
      (fun point => hpositive (point, 0)))
    (fun point => inv_ne_zero (hpositive (point, 0)))

theorem initialLapseScaling_zero (lapse : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hpositive : ∀ point, lapse point ≠ 0) (point : S) :
    initialLapseScaling lapse hlapse hpositive (point, 0) = (point, 0) :=
  timeScaling_zero _ _ _ point

theorem initialLapseScaling_differential_zero (lapse : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hpositive : ∀ point, lapse point ≠ 0) (point : S)
    (vector : SurfaceTangent point × ℝ) :
    mfderiv model model (initialLapseScaling lapse hlapse hpositive) (point, 0) vector =
      (vector.1, (lapse (point, 0))⁻¹ * vector.2) :=
  timeScaling_differential_zero _ _ _ point vector

theorem normalized_native_metric_zero (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, lapse point ≠ 0) (point : S)
    (hfactorZero : factor (point, 0) = 0) (first second : SurfaceTangent point × ℝ) :
    SmoothMetricPullback.form (I := model) (J := model) (smoothMetric surface data lapse factor hlapse hfactor hpositive)
      (initialLapseScaling lapse hlapse hpositive) (point, 0) first second =
      first.2 * second.2 + surface.inducedMetric data point first.1 second.1 := by
  rw [SmoothMetricPullback.form_apply]
  change metricForm surface data lapse factor
    (initialLapseScaling lapse hlapse hpositive (point, 0))
    ((mfderiv model model (initialLapseScaling lapse hlapse hpositive) (point, 0) first).1,
      (mfderiv model model (initialLapseScaling lapse hlapse hpositive) (point, 0) first).2)
    ((mfderiv model model (initialLapseScaling lapse hlapse hpositive) (point, 0) second).1,
      (mfderiv model model (initialLapseScaling lapse hlapse hpositive) (point, 0) second).2) = _
  simp only [initialLapseScaling_differential_zero, Prod.fst, Prod.snd]
  rw [initialLapseScaling_zero]
  rw [metricForm_apply, hfactorZero]
  simp only [mul_zero, Real.exp_zero, one_mul]
  field_simp [hpositive (point, 0)]
  <;> ring

theorem normalized_native_tensor_zero (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hpositive : ∀ point, lapse point ≠ 0) (point : S)
    (hfactorZero : factor (point, 0) = 0) (first second : SurfaceTangent point × ℝ) :
    SmoothMetricPullback.tensor (I := model) (J := model)
      (tensorForm surface data lapse factor coefficient normalCorrection field)
      (initialLapseScaling lapse hlapse hpositive) (point, 0) first second =
      (coefficient (point, 0) + normalCorrection (point, 0) / lapse (point, 0)) *
          first.2 * second.2 +
        first.2 * surface.inducedMetric data point (field (point, 0)) second.1 +
        second.2 * surface.inducedMetric data point (field (point, 0)) first.1 +
        coefficient (point, 0) * surface.inducedMetric data point first.1 second.1 := by
  change tensorForm surface data lapse factor coefficient normalCorrection field
    (initialLapseScaling lapse hlapse hpositive (point, 0))
    ((mfderiv model model (initialLapseScaling lapse hlapse hpositive) (point, 0) first).1,
      (mfderiv model model (initialLapseScaling lapse hlapse hpositive) (point, 0) first).2)
    ((mfderiv model model (initialLapseScaling lapse hlapse hpositive) (point, 0) second).1,
      (mfderiv model model (initialLapseScaling lapse hlapse hpositive) (point, 0) second).2) = _
  simp only [initialLapseScaling_differential_zero, Prod.fst, Prod.snd]
  rw [initialLapseScaling_zero, tensorForm_apply, hfactorZero]
  simp only [mul_zero, Real.exp_zero, mul_one]
  field_simp [hpositive (point, 0)]
  <;> ring

def seamNormalizedCompactInitialData (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hnormalCorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ normalCorrection)
    (hfield : ContMDiff model (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
    (hpositive : ∀ point, lapse point ≠ 0)
    [CompactSpace S] {left right : ℝ} [Fact (left < right)] :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
    SmoothInitialData (S × Icc left right) := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
  letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
  exact {
    metric := SmoothMetricPullback.metric
      (smoothMetric surface data lapse factor hlapse hfactor hpositive)
      (seamNormalizedInclusion lapse hlapse hpositive)
      (seamNormalizedInclusion_smooth lapse hlapse hpositive)
      (seamNormalizedInclusion_differential_injective lapse hlapse hpositive)
    secondFundamentalForm := SmoothMetricPullback.tensor
      (tensorForm surface data lapse factor coefficient normalCorrection field)
      (seamNormalizedInclusion lapse hlapse hpositive)
    tensor_symmetric := fun point first second =>
      tensorForm_symmetric surface data lapse factor coefficient normalCorrection field
        (seamNormalizedInclusion lapse hlapse hpositive point)
        (mfderiv (𝓡∂ 3) model (seamNormalizedInclusion lapse hlapse hpositive) point first)
        (mfderiv (𝓡∂ 3) model (seamNormalizedInclusion lapse hlapse hpositive) point second)
    tensor_smooth := SmoothMetricPullback.tensor_smooth
      (tensorForm surface data lapse factor coefficient normalCorrection field)
      (tensorForm_smooth surface data hlapse hfactor hcoefficient hnormalCorrection hfield)
      (seamNormalizedInclusion lapse hlapse hpositive)
      (seamNormalizedInclusion_smooth lapse hlapse hpositive)
    compact_boundary := compactHalfSpace_boundary_compact }

theorem seamNormalizedCompactInitialData_fields (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hnormalCorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ normalCorrection)
    (hfield : ContMDiff model (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
    (hpositive : ∀ point, lapse point ≠ 0)
    [CompactSpace S] {left right : ℝ} [Fact (left < right)]
    (point : S × Icc left right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := compactHalfSpace_isManifold
    ∀ first second : SpatialTangent point,
      let actual := seamNormalizedCompactInitialData surface data lapse factor coefficient normalCorrection
        field hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
      let inclusion := seamNormalizedInclusion lapse hlapse hpositive
      actual.metric.inner point first second =
        metricForm surface data lapse factor (inclusion point)
          (mfderiv (𝓡∂ 3) model inclusion point first) (mfderiv (𝓡∂ 3) model inclusion point second) ∧
      actual.secondFundamentalForm point first second =
        tensorForm surface data lapse factor coefficient normalCorrection field (inclusion point)
          (mfderiv (𝓡∂ 3) model inclusion point first) (mfderiv (𝓡∂ 3) model inclusion point second) := by
  intro first second
  exact ⟨rfl, rfl⟩

end

end JSPPenrose.ProductCollar
