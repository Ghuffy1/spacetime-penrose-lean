module

public import JSPPenrose.EmbeddedSurfaceDistance
public import JSPPenrose.LocalMeasureComparison
public import Mathlib.MeasureTheory.Measure.Comap

/-!
The normalized Hausdorff surface measure in the ambient Riemannian
distance agrees with the induced intrinsic surface measure.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology Bundle NNReal

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] [T2Space S]

local instance : MeasurableSpace M := borel _
local instance : BorelSpace M := ⟨rfl⟩
local instance : MeasurableSpace S := borel _
local instance : BorelSpace S := ⟨rfl⟩

/-- Pull back the original ambient surface measure by the actual embedding. -/
def ambientAreaPullback (surface : EmbeddedSurface M S) (data : SmoothInitialData M) : Measure S :=
  Measure.comap surface.map data.surfaceAreaMeasure

theorem ambientAreaPullback_apply (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (himage : MeasurableSet (range surface.map)) {region : Set S}
    (hregion : MeasurableSet region) :
    surface.ambientAreaPullback data region = data.surfaceAreaMeasure (surface.map '' region) := by
  have hembedding := surface.smoothEmbedding.isEmbedding.measurableEmbedding himage
  exact Measure.comap_apply surface.map hembedding.injective
    (fun _ h => hembedding.measurableSet_image.mpr h) data.surfaceAreaMeasure hregion

/-- Local comparison constants tend to one, so the two genuine surface measures agree. -/
theorem ambientAreaPullback_apply_eq_induced (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (himage : MeasurableSet (range surface.map))
    {region : Set S} (hregion : MeasurableSet region) (hlindelof : IsLindelof region) :
    surface.ambientAreaPullback data region = surface.inducedAreaMeasure data region := by
  letI : EMetricSpace M := data.metricEMetricSpace
  letI : EMetricSpace S := surface.inducedEMetricSpace data
  apply GeometricMeasure.measure_eq_of_locally_arbitrarily_close
    (surface.ambientAreaPullback data) (surface.inducedAreaMeasure data)
    hregion hlindelof 6
  intro factor hfactor center _
  obtain ⟨neighborhood, hneighborhood, hcomparison⟩ :=
    surface.exists_local_distance_comparison data center hfactor
  refine ⟨neighborhood, hneighborhood, ?_⟩
  intro subset hsubset hcontained
  rw [surface.ambientAreaPullback_apply data himage hsubset]
  constructor
  · have hfactorOne : (1 : ℝ≥0∞) ≤ (factor : ℝ≥0∞) ^ 6 := by
      exact one_le_pow₀ (by exact_mod_cast hfactor.le)
    calc
      data.surfaceAreaMeasure (surface.map '' subset) ≤ surface.inducedAreaMeasure data subset :=
        surface.surfaceAreaMeasure_image_le_induced data subset
      _ = 1 * surface.inducedAreaMeasure data subset := (one_mul _).symm
      _ ≤ (factor : ℝ≥0∞) ^ 6 * surface.inducedAreaMeasure data subset :=
        mul_le_mul_left hfactorOne _
  · letI : Nonempty S := ⟨center⟩
    let inverse : M → S := invFun surface.map
    have hinverse (point : S) : inverse (surface.map point) = point :=
      leftInverse_invFun surface.smoothEmbedding.isEmbedding.injective point
    have hinverseLipschitz : LipschitzOnWith (factor ^ 3) inverse
        (surface.map '' neighborhood) := by
      rintro _ ⟨first, hfirst, rfl⟩ _ ⟨second, hsecond, rfl⟩
      rw [hinverse, hinverse, ENNReal.coe_pow]
      exact hcomparison first hfirst second hsecond
    have hinverseImage : inverse '' (surface.map '' subset) = subset := by
      rw [image_image]
      change (inverse ∘ surface.map) '' subset = subset
      have hidentity : inverse ∘ surface.map = id := funext hinverse
      rw [hidentity, image_id]
    have h := GeometricMeasure.lipschitzOn_image_le 2
      (hinverseLipschitz.mono (image_mono hcontained))
    rw [hinverseImage] at h
    change GeometricMeasure.ofDimension 2 S subset ≤
      (factor : ℝ≥0∞) ^ 6 * GeometricMeasure.ofDimension 2 M (surface.map '' subset)
    simpa only [ENNReal.coe_pow, ENNReal.rpow_natCast, ← pow_mul] using h

theorem surfaceAreaMeasure_image_eq_induced (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (himage : MeasurableSet (range surface.map))
    {region : Set S} (hregion : MeasurableSet region) (hlindelof : IsLindelof region) :
    data.surfaceAreaMeasure (surface.map '' region) = surface.inducedAreaMeasure data region := by
  rw [← surface.ambientAreaPullback_apply data himage hregion]
  exact surface.ambientAreaPullback_apply_eq_induced data himage hregion hlindelof

/-- Every compact embedded surface has the same total ambient and intrinsic area. -/
theorem area_eq_induced [CompactSpace S] (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) :
    surface.area data = surface.inducedAreaMeasure data univ := by
  have himage : MeasurableSet (range surface.map) := surface.compact_range.isClosed.measurableSet
  have h := surface.surfaceAreaMeasure_image_eq_induced data himage MeasurableSet.univ
    isCompact_univ.isLindelof
  simpa only [area, image_univ] using h

end

end JSPPenrose.EmbeddedSurface
