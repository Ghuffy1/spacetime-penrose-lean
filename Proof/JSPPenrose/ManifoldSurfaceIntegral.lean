module

public import JSPPenrose.ManifoldSurfaceArea
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Integral transport through an actual embedded surface parametrization.
The measure identity follows from the proved Hausdorff area formula,
and its density is the metric Gram determinant of the actual differential.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Filter Function Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem parametricSurfaceMeasure_eq (data : SmoothInitialData M)
    (parametrization : SurfacePoint → M) (domain : Set SurfacePoint) (hopen : IsOpen domain)
    (hsmooth : ContMDiffOn 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) 1 parametrization domain)
    (hinjective : ∀ point ∈ domain,
      Injective (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) parametrization point))
    (hembedding : MeasurableEmbedding (fun point : domain => parametrization point.val)) :
    data.parametricSurfaceMeasure parametrization domain =
      ((MeasureTheory.volume : Measure SurfacePoint).withDensity
        (fun point => ENNReal.ofReal (data.parametricAreaDensity parametrization point))).restrict domain := by
  ext subset hsubset
  have hintersection : MeasurableSet (subset ∩ domain) := hsubset.inter hopen.measurableSet
  have hpreimage : (Subtype.val : domain → SurfacePoint) ⁻¹' subset =
      (Subtype.val : domain → SurfacePoint) ⁻¹' (subset ∩ domain) := by
    ext point
    simp only [mem_preimage, mem_inter_iff, point.property, and_true]
  have hrestriction : data.parametricSurfaceMeasure parametrization domain subset =
      data.parametricSurfaceMeasure parametrization domain (subset ∩ domain) := by
    unfold parametricSurfaceMeasure
    rw [Measure.map_apply measurable_subtype_coe hsubset,
      Measure.map_apply measurable_subtype_coe hintersection, hpreimage]
  rw [hrestriction, data.parametricSurfaceMeasure_apply parametrization domain hembedding
    hintersection inter_subset_right, data.parametric_surface_area parametrization domain hopen
    hsmooth hinjective hembedding hintersection inter_subset_right,
    Measure.restrict_apply hsubset, withDensity_apply _ hintersection]

theorem parametricSurfaceMeasure_map (data : SmoothInitialData M)
    (parametrization : SurfacePoint → M) (domain : Set SurfacePoint)
    (hdomain : MeasurableSet domain)
    (hembedding : MeasurableEmbedding (fun point : domain => parametrization point.val)) :
    Measure.map parametrization (data.parametricSurfaceMeasure parametrization domain) =
      data.surfaceAreaMeasure.restrict (parametrization '' domain) := by
  let sourceMeasure := data.surfaceAreaMeasure.comap (fun point : domain => parametrization point.val)
  have hparameterMeasurable : AEMeasurable parametrization
      (Measure.map (Subtype.val : domain → SurfacePoint) sourceMeasure) := by
    rw [(MeasurableEmbedding.subtype_coe hdomain).aemeasurable_map_iff]
    exact hembedding.measurable.aemeasurable
  change Measure.map parametrization (Measure.map (Subtype.val : domain → SurfacePoint) sourceMeasure) = _
  rw [AEMeasurable.map_map_of_aemeasurable hparameterMeasurable measurable_subtype_coe.aemeasurable]
  have hmap := hembedding.map_comap data.surfaceAreaMeasure
  have hrange : range (fun point : domain => parametrization point.val) = parametrization '' domain := by
    ext point
    constructor
    · rintro ⟨original, rfl⟩
      exact ⟨original.val, original.property, rfl⟩
    · rintro ⟨original, horiginal, rfl⟩
      exact ⟨⟨original, horiginal⟩, rfl⟩
  simpa only [Function.comp_def, hrange, sourceMeasure] using hmap

theorem integrable_parametricSurfaceMeasure_iff (data : SmoothInitialData M)
    (parametrization : SurfacePoint → M) (domain : Set SurfacePoint) (hopen : IsOpen domain)
    (hsmooth : ContMDiffOn 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) 1 parametrization domain)
    (hinjective : ∀ point ∈ domain,
      Injective (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) parametrization point))
    (hembedding : MeasurableEmbedding (fun point : domain => parametrization point.val))
    (function : M → ℝ) :
    IntegrableOn function (parametrization '' domain) data.surfaceAreaMeasure ↔
      IntegrableOn (fun coordinate => data.parametricAreaDensity parametrization coordinate *
        function (parametrization coordinate)) domain MeasureTheory.volume := by
  let sourceMeasure := data.surfaceAreaMeasure.comap (fun point : domain => parametrization point.val)
  have hsubtype := MeasurableEmbedding.subtype_coe hopen.measurableSet
  have hrange : range (fun point : domain => parametrization point.val) = parametrization '' domain := by
    ext point
    constructor
    · rintro ⟨original, rfl⟩
      exact ⟨original.val, original.property, rfl⟩
    · rintro ⟨original, horiginal, rfl⟩
      exact ⟨⟨original, horiginal⟩, rfl⟩
  have hintegrable : IntegrableOn function (parametrization '' domain) data.surfaceAreaMeasure ↔
      Integrable (function ∘ parametrization) (data.parametricSurfaceMeasure parametrization domain) := by
    change Integrable function (data.surfaceAreaMeasure.restrict (parametrization '' domain)) ↔ _
    rw [← hrange, ← hembedding.map_comap data.surfaceAreaMeasure, hembedding.integrable_map_iff]
    change Integrable (fun point : domain => function (parametrization point.val)) sourceMeasure ↔ _
    exact (hsubtype.integrable_map_iff (μ := sourceMeasure) (g := function ∘ parametrization)).symm
  rw [hintegrable, data.parametricSurfaceMeasure_eq parametrization domain hopen hsmooth hinjective
    hembedding, MeasureTheory.restrict_withDensity hopen.measurableSet]
  have hdensity : ContinuousOn (data.parametricAreaDensity parametrization) domain := by
    intro point hpoint
    exact (data.parametricAreaDensity_continuousAt parametrization
      ((hsmooth point hpoint).contMDiffAt (hopen.mem_nhds hpoint))).continuousWithinAt
  have h := integrable_withDensity_iff_integrable_smul₀'
    (μ := (MeasureTheory.volume : Measure SurfacePoint).restrict domain)
    (g := function ∘ parametrization) (hdensity.aemeasurable hopen.measurableSet).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
  simpa +instances only [IntegrableOn, parametricAreaDensity,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul, Function.comp_def] using! h

theorem integral_parametricSurfaceMeasure (data : SmoothInitialData M)
    (parametrization : SurfacePoint → M) (domain : Set SurfacePoint) (hopen : IsOpen domain)
    (hsmooth : ContMDiffOn 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) 1 parametrization domain)
    (hinjective : ∀ point ∈ domain,
      Injective (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) parametrization point))
    (hembedding : MeasurableEmbedding (fun point : domain => parametrization point.val))
    (function : M → ℝ) :
    (∫ point in parametrization '' domain, function point ∂data.surfaceAreaMeasure) =
      ∫ coordinate in domain, data.parametricAreaDensity parametrization coordinate *
        function (parametrization coordinate) := by
  let sourceMeasure := data.surfaceAreaMeasure.comap (fun point : domain => parametrization point.val)
  have hsubtype := MeasurableEmbedding.subtype_coe hopen.measurableSet
  have hleft : (∫ point in parametrization '' domain, function point ∂data.surfaceAreaMeasure) =
      ∫ coordinate : domain, function (parametrization coordinate.val) ∂sourceMeasure := by
    have hmap := hembedding.map_comap data.surfaceAreaMeasure
    have hrange : range (fun point : domain => parametrization point.val) = parametrization '' domain := by
      ext point
      constructor
      · rintro ⟨original, rfl⟩
        exact ⟨original.val, original.property, rfl⟩
      · rintro ⟨original, horiginal, rfl⟩
        exact ⟨⟨original, horiginal⟩, rfl⟩
    rw [← hrange, ← hmap]
    exact hembedding.integral_map function
  have hright : (∫ coordinate, function (parametrization coordinate)
      ∂data.parametricSurfaceMeasure parametrization domain) =
      ∫ coordinate : domain, function (parametrization coordinate.val) ∂sourceMeasure :=
    hsubtype.integral_map (function ∘ parametrization)
  have htransport : (∫ point in parametrization '' domain, function point ∂data.surfaceAreaMeasure) =
      ∫ coordinate, function (parametrization coordinate)
        ∂data.parametricSurfaceMeasure parametrization domain := hleft.trans hright.symm
  rw [htransport, data.parametricSurfaceMeasure_eq parametrization domain hopen hsmooth
    hinjective hembedding]
  have hdensity : ContinuousOn (data.parametricAreaDensity parametrization) domain := by
    intro point hpoint
    exact (data.parametricAreaDensity_continuousAt parametrization
      ((hsmooth point hpoint).contMDiffAt (hopen.mem_nhds hpoint))).continuousWithinAt
  have hchange := setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    (μ := (MeasureTheory.volume : Measure SurfacePoint))
    (f := fun coordinate => ENNReal.ofReal (data.parametricAreaDensity parametrization coordinate))
    (s := domain) (hdensity.aemeasurable hopen.measurableSet).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (fun coordinate => function (parametrization coordinate)) hopen.measurableSet
  rw [hchange]
  apply integral_congr_ae
  exact Eventually.of_forall fun coordinate => by
    change (ENNReal.ofReal (data.parametricAreaDensity parametrization coordinate)).toReal *
      function (parametrization coordinate) = _
    rw [ENNReal.toReal_ofReal ((by unfold parametricAreaDensity; exact Real.sqrt_nonneg _))]

end

end JSPPenrose.SmoothInitialData
