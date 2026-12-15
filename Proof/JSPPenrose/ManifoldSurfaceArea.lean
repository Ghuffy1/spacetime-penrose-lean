module

public import JSPPenrose.NormalizedBoundaryMeasure
public import JSPPenrose.LocalImmersionArea
public import JSPPenrose.LocalMeasureComparison
public import JSPPenrose.SurfaceArea
public import Mathlib.MeasureTheory.Measure.Comap

/-!
The Hausdorff area of an embedded parametrized surface is the integral
of its induced Gram-determinant density. The ambient surface may meet
the original manifold boundary. All metric comparisons use the actual
Riemannian distance and the actual differential of the parametrization.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Function Manifold Matrix MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

def parametricMetricGram (data : SmoothInitialData M) (parametrization : SurfacePoint → M)
    (point : SurfacePoint) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun row column => data.metric.inner (parametrization point)
    (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) parametrization point
      (EuclideanSpace.basisFun (Fin 2) ℝ row))
    (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) parametrization point
      (EuclideanSpace.basisFun (Fin 2) ℝ column))

def parametricAreaDensity (data : SmoothInitialData M) (parametrization : SurfacePoint → M)
    (point : SurfacePoint) : ℝ := Real.sqrt (data.parametricMetricGram parametrization point).det

theorem parametricAreaDensity_eq_normDet (data : SmoothInitialData M)
    (parametrization : SurfacePoint → M) (point : SurfacePoint) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    data.parametricAreaDensity parametrization point =
      LinearMap.normDet (𝕜 := ℝ) (U := SurfacePoint)
        (V := SpatialTangent (parametrization point))
        (by simpa +instances only using!
          (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) parametrization point).toLinearMap) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let derivative : SurfacePoint →ₗ[ℝ] SpatialTangent (parametrization point) := by
    simpa +instances only using!
      (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) parametrization point).toLinearMap
  have hgram : Matrix.gram ℝ (fun index =>
      derivative (EuclideanSpace.basisFun (Fin 2) ℝ index)) =
      data.parametricMetricGram parametrization point := by
    ext row column
    rfl
  have hsquare := derivative.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin 2) ℝ)
  rw [hgram] at hsquare
  change Real.sqrt (data.parametricMetricGram parametrization point).det = derivative.normDet
  rw [← hsquare]
  exact Real.sqrt_sq derivative.normDet_nonneg

theorem parametricAreaDensity_pos (data : SmoothInitialData M)
    (parametrization : SurfacePoint → M) (point : SurfacePoint)
    (hinjective : Injective (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) parametrization point)) :
    0 < data.parametricAreaDensity parametrization point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  rw [data.parametricAreaDensity_eq_normDet]
  let derivative : SurfacePoint →ₗ[ℝ] SpatialTangent (parametrization point) := by
    simpa +instances only using!
      (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) parametrization point).toLinearMap
  have hnonzero : derivative.normDet ≠ 0 :=
    (derivative.normDet_ne_zero_tfae.out 1 5).mpr hinjective
  exact lt_of_le_of_ne derivative.normDet_nonneg hnonzero.symm

theorem parametricAreaDensity_continuousAt (data : SmoothInitialData M)
    (parametrization : SurfacePoint → M) {point : SurfacePoint}
    (hsmooth : ContMDiffAt 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) 1 parametrization point) :
    ContinuousAt (data.parametricAreaDensity parametrization) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  have hvector (vector : SurfacePoint) :
      ContinuousAt (fun coordinate => TotalSpace.mk' SpatialPoint (parametrization coordinate)
        (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) parametrization coordinate vector)) point := by
    have hconstant : ContMDiff 𝓘(ℝ, SurfacePoint) 𝓘(ℝ, SurfacePoint).tangent 1
        (fun coordinate : SurfacePoint => TotalSpace.mk' SurfacePoint
          (E := TangentSpace 𝓘(ℝ, SurfacePoint)) coordinate vector) := by
      apply contMDiff_vectorSpace_iff_contDiff.mpr
      exact contDiff_const
    have hderivative : ContinuousAt (tangentMap 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) parametrization)
        (TotalSpace.mk' SurfacePoint point vector) :=
      hsmooth.continuousAt_tangentMap (by norm_num)
    exact hderivative.comp
      (f := fun coordinate : SurfacePoint => TotalSpace.mk' SurfacePoint
        (E := TangentSpace 𝓘(ℝ, SurfacePoint)) coordinate vector)
      (x := point) hconstant.continuous.continuousAt
  have hgram : ContinuousAt (data.parametricMetricGram parametrization) point := by
    apply continuousAt_pi.mpr
    intro row
    apply continuousAt_pi.mpr
    intro column
    exact (hvector (EuclideanSpace.basisFun (Fin 2) ℝ row)).inner_bundle
      (hvector (EuclideanSpace.basisFun (Fin 2) ℝ column))
  exact Real.continuous_sqrt.continuousAt.comp
    (continuous_id.matrix_det.continuousAt.comp hgram)

def normalizedParametrization (data : SmoothInitialData M)
    (parametrization : SurfacePoint → M) (center : SurfacePoint)
    (coordinate : SurfacePoint) : SpatialTangent (parametrization center) :=
  RiemannianVolume.normalizedChart (I := 𝓡∂ 3) (parametrization center)
    (parametrization coordinate)

theorem normalizedParametrization_smoothAt (data : SmoothInitialData M)
    (parametrization : SurfacePoint → M) {center point : SurfacePoint}
    (hsmooth : ContMDiffAt 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) 1 parametrization point)
    (hsource : parametrization point ∈ (extChartAt (𝓡∂ 3) (parametrization center)).source) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    ContDiffAt ℝ 1 (data.normalizedParametrization parametrization center) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  exact ((RiemannianVolume.normalizedChart_smoothAt
    (I := 𝓡∂ 3) (parametrization center) hsource).comp point hsmooth).contDiffAt

theorem normalizedParametrization_fderiv_self (data : SmoothInitialData M)
    (parametrization : SurfacePoint → M) {center : SurfacePoint}
    (hsmooth : ContMDiffAt 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) 1 parametrization center) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    fderiv ℝ (data.normalizedParametrization parametrization center) center =
      mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) parametrization center := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hnormal := (RiemannianVolume.normalizedChart_smoothAt (I := 𝓡∂ 3)
    (parametrization center) (mem_extChartAt_source (parametrization center))).mdifferentiableAt
      one_ne_zero
  have h := mfderiv_comp center hnormal (hsmooth.mdifferentiableAt one_ne_zero)
  rw [RiemannianVolume.normalizedChart_mfderiv_self, ContinuousLinearMap.id_comp,
    mfderiv_eq_fderiv] at h
  convert! h using 1

def parametricSurfaceMeasure (data : SmoothInitialData M) (parametrization : SurfacePoint → M)
    (domain : Set SurfacePoint) : Measure SurfacePoint :=
  Measure.map (Subtype.val : domain → SurfacePoint)
    (data.surfaceAreaMeasure.comap (fun point : domain => parametrization point.val))

theorem parametricSurfaceMeasure_apply (data : SmoothInitialData M)
    (parametrization : SurfacePoint → M) (domain : Set SurfacePoint)
    (hembedding : MeasurableEmbedding (fun point : domain => parametrization point.val))
    {subset : Set SurfacePoint} (hsubset : MeasurableSet subset) (hdomain : subset ⊆ domain) :
    data.parametricSurfaceMeasure parametrization domain subset =
      data.surfaceAreaMeasure (parametrization '' subset) := by
  rw [parametricSurfaceMeasure, Measure.map_apply measurable_subtype_coe hsubset,
    Measure.comap_apply _ hembedding.injective (fun _ hs => hembedding.measurableSet_image.mpr hs)
      _ (measurable_subtype_coe hsubset)]
  congr 1
  ext value
  constructor
  · rintro ⟨point, hpoint, rfl⟩
    exact ⟨point.val, hpoint, rfl⟩
  · rintro ⟨point, hpoint, rfl⟩
    exact ⟨⟨point, hdomain hpoint⟩, hpoint, rfl⟩

theorem parametricSurfaceMeasure_local_comparison (data : SmoothInitialData M)
    (parametrization : SurfacePoint → M) (domain : Set SurfacePoint) (hopen : IsOpen domain)
    (hsmooth : ContMDiffOn 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) 1 parametrization domain)
    (hinjective : ∀ point ∈ domain,
      Injective (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) parametrization point))
    (hembedding : MeasurableEmbedding (fun point : domain => parametrization point.val))
    {center : SurfacePoint} (hcenter : center ∈ domain)
    {factor : ℝ≥0} (hfactor : 1 < factor) :
    ∃ neighborhood ∈ 𝓝 center, ∀ subset, MeasurableSet subset → subset ⊆ neighborhood →
      data.parametricSurfaceMeasure parametrization domain subset ≤ (factor : ℝ≥0∞) ^ 5 *
          ((MeasureTheory.volume : Measure SurfacePoint).withDensity
            (fun point => ENNReal.ofReal (data.parametricAreaDensity parametrization point))) subset ∧
        ((MeasureTheory.volume : Measure SurfacePoint).withDensity
            (fun point => ENNReal.ofReal (data.parametricAreaDensity parametrization point))) subset ≤
          (factor : ℝ≥0∞) ^ 5 * data.parametricSurfaceMeasure parametrization domain subset := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := data.metricEMetricSpace
  let : MeasurableSpace (SpatialTangent (parametrization center)) := borel _
  let : BorelSpace (SpatialTangent (parametrization center)) := ⟨rfl⟩
  have hsmoothAt := (hsmooth center hcenter).contMDiffAt (hopen.mem_nhds hcenter)
  have hnormalized := data.normalizedParametrization_smoothAt parametrization hsmoothAt
    (mem_extChartAt_source (parametrization center))
  have hderivative := data.normalizedParametrization_fderiv_self parametrization hsmoothAt
  have hnormalizedInjective : Injective
      (fderiv ℝ (data.normalizedParametrization parametrization center) center) := by
    rw [hderivative]
    exact hinjective center hcenter
  obtain ⟨linearNeighborhood, hlinearNeighborhood, hlinear⟩ :=
    GeometricMeasure.exists_area_comparison_of_contDiffAt hnormalized hnormalizedInjective hfactor
  obtain ⟨ambientNeighborhood, hambientNeighborhood, hambientSource, hambient⟩ :=
    RiemannianVolume.normalizedChart_measure_comparison_all_points (I := 𝓡∂ 3)
      2 (parametrization center) hfactor
  have hpreimage : parametrization ⁻¹' ambientNeighborhood ∈ 𝓝 center :=
    hsmoothAt.continuousAt.preimage_mem_nhds hambientNeighborhood
  have hdensity := data.parametricAreaDensity_continuousAt parametrization hsmoothAt
  have hdensityPositive := data.parametricAreaDensity_pos parametrization center (hinjective center hcenter)
  have hfactorReal : (1 : ℝ) < factor := by exact_mod_cast hfactor
  have hupper : ∀ᶠ point in 𝓝 center,
      data.parametricAreaDensity parametrization center < factor * data.parametricAreaDensity parametrization point :=
    continuousAt_const.eventually_lt (continuousAt_const.mul hdensity) (by nlinarith)
  have hlower : ∀ᶠ point in 𝓝 center,
      data.parametricAreaDensity parametrization point < factor * data.parametricAreaDensity parametrization center :=
    hdensity.eventually_lt continuousAt_const (by nlinarith)
  let neighborhood := domain ∩ linearNeighborhood ∩ parametrization ⁻¹' ambientNeighborhood ∩
    {point | data.parametricAreaDensity parametrization center <
      factor * data.parametricAreaDensity parametrization point} ∩
    {point | data.parametricAreaDensity parametrization point <
      factor * data.parametricAreaDensity parametrization center}
  have hneighborhood : neighborhood ∈ 𝓝 center :=
    inter_mem (inter_mem (inter_mem (inter_mem (hopen.mem_nhds hcenter) hlinearNeighborhood)
      hpreimage) hupper) hlower
  refine ⟨neighborhood, hneighborhood, ?_⟩
  intro subset hsubset hcontained
  have hsubsetDomain : subset ⊆ domain := fun point hpoint => (hcontained hpoint).1.1.1.1
  have hsubsetLinear : subset ⊆ linearNeighborhood := fun point hpoint => (hcontained hpoint).1.1.1.2
  have hsubsetAmbient : parametrization '' subset ⊆ ambientNeighborhood := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact (hcontained hpoint).1.1.2
  have hlinearComparison := hlinear subset hsubsetLinear
  rw [hderivative, ← data.parametricAreaDensity_eq_normDet] at hlinearComparison
  have hlinearComparison' :
      GeometricMeasure.ofDimension 2 (SpatialTangent (parametrization center))
          (data.normalizedParametrization parametrization center '' subset) ≤
        (factor : ℝ≥0∞) ^ 2 *
          (ENNReal.ofReal (data.parametricAreaDensity parametrization center) * MeasureTheory.volume subset) ∧
      (ENNReal.ofReal (data.parametricAreaDensity parametrization center) * MeasureTheory.volume subset) ≤
        (factor : ℝ≥0∞) ^ 2 *
          GeometricMeasure.ofDimension 2 (SpatialTangent (parametrization center))
            (data.normalizedParametrization parametrization center '' subset) := by
    simpa only [SurfacePoint, finrank_euclideanSpace_fin] using hlinearComparison
  have hambientComparison := hambient (parametrization '' subset) hsubsetAmbient
  have himage : RiemannianVolume.normalizedChart (I := 𝓡∂ 3) (parametrization center) ''
      (parametrization '' subset) = data.normalizedParametrization parametrization center '' subset :=
    image_image _ _ _
  rw [himage] at hambientComparison
  have hconstantToIntegral : ENNReal.ofReal (data.parametricAreaDensity parametrization center) *
      MeasureTheory.volume subset ≤ (factor : ℝ≥0∞) *
        ∫⁻ point in subset, ENNReal.ofReal (data.parametricAreaDensity parametrization point) := by
    rw [← setLIntegral_const subset (ENNReal.ofReal (data.parametricAreaDensity parametrization center)),
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply setLIntegral_mono' hsubset
    intro point hpoint
    have h := ENNReal.ofReal_le_ofReal (hcontained hpoint).1.2.le
    rw [ENNReal.ofReal_mul (p := (factor : ℝ))
      (q := data.parametricAreaDensity parametrization point) (by positivity),
      ENNReal.ofReal_coe_nnreal] at h
    exact h
  have hIntegralToConstant :
      (∫⁻ point in subset, ENNReal.ofReal (data.parametricAreaDensity parametrization point)) ≤
        (factor : ℝ≥0∞) * (ENNReal.ofReal (data.parametricAreaDensity parametrization center) *
          MeasureTheory.volume subset) := by
    rw [← setLIntegral_const subset (ENNReal.ofReal (data.parametricAreaDensity parametrization center)),
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply setLIntegral_mono' hsubset
    intro point hpoint
    have h := ENNReal.ofReal_le_ofReal (hcontained hpoint).2.le
    rw [ENNReal.ofReal_mul (p := (factor : ℝ))
      (q := data.parametricAreaDensity parametrization center) (by positivity),
      ENNReal.ofReal_coe_nnreal] at h
    exact h
  rw [data.parametricSurfaceMeasure_apply parametrization domain hembedding hsubset hsubsetDomain,
    withDensity_apply _ hsubset]
  change data.surfaceAreaMeasure (parametrization '' subset) ≤ _ ∧
    _ ≤ (factor : ℝ≥0∞) ^ 5 * data.surfaceAreaMeasure (parametrization '' subset)
  have hambientMeasure : GeometricMeasure.ofDimension 2 M = data.surfaceAreaMeasure := rfl
  rw [hambientMeasure] at hambientComparison
  constructor
  · calc
      _ ≤ (factor : ℝ≥0∞) ^ 2 * GeometricMeasure.ofDimension 2
          (SpatialTangent (parametrization center))
          (data.normalizedParametrization parametrization center '' subset) := hambientComparison.2
      _ ≤ (factor : ℝ≥0∞) ^ 2 * ((factor : ℝ≥0∞) ^ 2 *
          (ENNReal.ofReal (data.parametricAreaDensity parametrization center) * MeasureTheory.volume subset)) := by
            exact mul_le_mul_right hlinearComparison'.1 ((factor : ℝ≥0∞) ^ 2)
      _ ≤ (factor : ℝ≥0∞) ^ 2 * ((factor : ℝ≥0∞) ^ 2 * ((factor : ℝ≥0∞) *
          ∫⁻ point in subset, ENNReal.ofReal (data.parametricAreaDensity parametrization point))) := by
            exact mul_le_mul_right
              (mul_le_mul_right hconstantToIntegral ((factor : ℝ≥0∞) ^ 2))
              ((factor : ℝ≥0∞) ^ 2)
      _ = _ := by ring
  · calc
      _ ≤ (factor : ℝ≥0∞) * (ENNReal.ofReal (data.parametricAreaDensity parametrization center) *
          MeasureTheory.volume subset) := hIntegralToConstant
      _ ≤ (factor : ℝ≥0∞) * ((factor : ℝ≥0∞) ^ 2 * GeometricMeasure.ofDimension 2
          (SpatialTangent (parametrization center))
          (data.normalizedParametrization parametrization center '' subset)) := by
            exact mul_le_mul_right hlinearComparison'.2 (factor : ℝ≥0∞)
      _ ≤ (factor : ℝ≥0∞) * ((factor : ℝ≥0∞) ^ 2 * ((factor : ℝ≥0∞) ^ 2 *
          data.surfaceAreaMeasure (parametrization '' subset))) := by
            exact mul_le_mul_right
              (mul_le_mul_right hambientComparison.1 ((factor : ℝ≥0∞) ^ 2))
              (factor : ℝ≥0∞)
      _ = _ := by ring

theorem parametric_surface_area (data : SmoothInitialData M)
    (parametrization : SurfacePoint → M) (domain : Set SurfacePoint) (hopen : IsOpen domain)
    (hsmooth : ContMDiffOn 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) 1 parametrization domain)
    (hinjective : ∀ point ∈ domain,
      Injective (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) parametrization point))
    (hembedding : MeasurableEmbedding (fun point : domain => parametrization point.val))
    {subset : Set SurfacePoint} (hsubset : MeasurableSet subset) (hdomain : subset ⊆ domain) :
    data.surfaceAreaMeasure (parametrization '' subset) =
      ∫⁻ point in subset, ENNReal.ofReal (data.parametricAreaDensity parametrization point) := by
  have h := GeometricMeasure.measure_eq_of_locally_arbitrarily_close
    (data.parametricSurfaceMeasure parametrization domain)
    ((MeasureTheory.volume : Measure SurfacePoint).withDensity
      (fun point => ENNReal.ofReal (data.parametricAreaDensity parametrization point)))
    hsubset (HereditarilyLindelofSpace.isLindelof subset) 5 (by
      intro factor hfactor center hcenter
      exact data.parametricSurfaceMeasure_local_comparison parametrization domain hopen hsmooth
        hinjective hembedding (hdomain hcenter) hfactor)
  rwa [data.parametricSurfaceMeasure_apply parametrization domain hembedding hsubset hdomain,
    withDensity_apply _ hsubset] at h

theorem parametric_surface_area_of_embedding (data : SmoothInitialData M)
    (parametrization : SurfacePoint → M) (domain : Set SurfacePoint) (hopen : IsOpen domain)
    (hsmooth : ContMDiffOn 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) 1 parametrization domain)
    (hinjective : ∀ point ∈ domain,
      Injective (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) parametrization point))
    (hembedding : Topology.IsEmbedding (fun point : domain => parametrization point.val))
    {subset : Set SurfacePoint} (hsubset : MeasurableSet subset) (hdomain : subset ⊆ domain) :
    data.surfaceAreaMeasure (parametrization '' subset) =
      ∫⁻ point in subset, ENNReal.ofReal (data.parametricAreaDensity parametrization point) := by
  letI : LocallyCompactSpace domain := hopen.locallyCompactSpace
  have hcontinuous : Continuous (fun point : domain => parametrization point.val) :=
    continuousOn_iff_continuous_restrict.mp hsmooth.continuousOn
  obtain ⟨compactSets, hcompactSets, hcover⟩ := isSigmaCompact_range hcontinuous
  have hrange : MeasurableSet (range (fun point : domain => parametrization point.val)) := by
    rw [← hcover]
    exact MeasurableSet.iUnion (fun index => (hcompactSets index).isClosed.measurableSet)
  exact data.parametric_surface_area parametrization domain hopen hsmooth hinjective
    (hembedding.measurableEmbedding hrange) hsubset hdomain

end

end JSPPenrose.SmoothInitialData
