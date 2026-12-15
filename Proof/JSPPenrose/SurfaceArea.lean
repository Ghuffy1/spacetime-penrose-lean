module

public import JSPPenrose.SurfaceExpansion
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
Surface area uses normalized two-dimensional Hausdorff measure for the
original Riemannian distance. Finite Lipschitz chart covers give finite area.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

namespace SmoothInitialData

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

def surfaceAreaMeasure (data : SmoothInitialData M) : Measure M :=
  letI : EMetricSpace M := data.metricEMetricSpace
  GeometricMeasure.ofDimension 2 M

theorem surfaceAreaMeasure_timeReverse (data : SmoothInitialData M) :
    data.timeReverse.surfaceAreaMeasure = data.surfaceAreaMeasure := rfl

omit [IsManifold (𝓡 2) ∞ S] in
/-- A smooth map from a surface has finite image area near every source point. -/
theorem exists_finiteArea_image_nhds (data : SmoothInitialData M) {function : S → M}
    (hfunction : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ function) (point : S) :
    ∃ neighborhood ∈ 𝓝 point, data.surfaceAreaMeasure (function '' neighborhood) < ⊤ := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := data.metricEMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let domainChart := extChartAt (𝓡 2) point
  let ambientChart := extChartAt (𝓡∂ 3) (function point)
  let center := domainChart point
  let parameterization := function ∘ domainChart.symm
  let coordinateMap := ambientChart ∘ parameterization
  have hparameterization : ContinuousAt parameterization center :=
    hfunction.continuous.continuousAt.comp
      (continuousAt_extChartAt_symm point)
  have hvalue : parameterization center = function point := by
    simp [parameterization, center, domainChart]
  obtain ⟨ambientConstant, _, hbound⟩ :=
    eventually_eNorm_mfderivWithin_symm_extChartAt_lt (𝓡∂ 3) (function point)
  obtain ⟨ambientRadius, hambientRadius, hambient⟩ : ∃ radius > 0,
      ball (ambientChart (function point)) radius ∩ range (𝓡∂ 3) ⊆
        ambientChart.target ∩
          {y | ‖mfderiv[range (𝓡∂ 3)] ambientChart.symm y‖ₑ < ambientConstant} :=
    mem_nhdsWithin_iff.1 (inter_mem (extChartAt_target_mem_nhdsWithin _) (by
      convert! hbound using 1))
  let ambientSet := ball (ambientChart (function point)) ambientRadius ∩ range (𝓡∂ 3)
  have hambientLip : LipschitzOnWith ambientConstant ambientChart.symm ambientSet :=
    RiemannianVolume.inverseChart_lipschitzOn (function point)
      ((convex_ball _ _).inter (𝓡∂ 3).convex_range)
      (fun _ hy => (hambient hy).1) (fun _ hy => by
        simpa only [ambientChart] using (hambient hy).2.le)
  have hambientNhds : ambientChart ⁻¹' ambientSet ∈ 𝓝 (function point) := by
    apply extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (by simp)
    change ball (ambientChart (function point)) ambientRadius ∩ range (𝓡∂ 3) ∈ _
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (ball_mem_nhds _ hambientRadius)
  have hsmooth : ContMDiffAt (𝓡 2) (𝓡∂ 3) 1 function point :=
    (hfunction.of_le (by simp)).contMDiffAt
  have hcoordinateSmooth : ContDiffAt ℝ 1 coordinateMap center := by
    simpa [coordinateMap, parameterization, center, domainChart, ambientChart,
      contDiffWithinAt_univ] using
      (contMDiffAt_iff.mp hsmooth).2
  obtain ⟨coordinateConstant, coordinateSet, hcoordinateSet, hcoordinateLip⟩ :=
    hcoordinateSmooth.exists_lipschitzOnWith
  have htargetNhds : parameterization ⁻¹' (ambientChart.source ∩
      ambientChart ⁻¹' ambientSet) ∈ 𝓝 center := by
    apply hparameterization.preimage_mem_nhds
    rw [hvalue]
    exact inter_mem (by simpa [ambientChart] using
      chart_source_mem_nhds (EuclideanHalfSpace 3) (function point)) hambientNhds
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hcoordinateSet htargetNhds)
  have hparameterizationLip : LipschitzOnWith (ambientConstant * coordinateConstant)
      parameterization (ball center radius) := by
    have hcomp := hambientLip.comp (hcoordinateLip.mono
      (fun _ hy => (hball hy).1)) (fun y hy => (hball hy).2.2)
    intro y hy z hz
    have hySource := (hball hy).2.1
    have hzSource := (hball hz).2.1
    simpa only [Function.comp_apply, coordinateMap,
      ambientChart.left_inv hySource, ambientChart.left_inv hzSource] using hcomp hy hz
  have himage : data.surfaceAreaMeasure (parameterization '' ball center radius) < ⊤ := by
    change GeometricMeasure.ofDimension 2 M (parameterization '' ball center radius) < ⊤
    apply (GeometricMeasure.lipschitzOn_image_le 2 hparameterizationLip).trans_lt
    rw [GeometricMeasure.euclidean_eq_volume]
    exact ENNReal.mul_lt_top (by finiteness) measure_ball_lt_top
  let neighborhood := domainChart.source ∩ domainChart ⁻¹' ball center radius
  have hneighborhood : neighborhood ∈ 𝓝 point := by
    apply inter_mem
    · simpa [domainChart] using chart_source_mem_nhds SurfacePoint point
    · apply extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (by simp)
      exact nhdsWithin_le_nhds (ball_mem_nhds _ hradius)
  refine ⟨neighborhood, hneighborhood, (measure_mono ?_).trans_lt himage⟩
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨domainChart p, hp.2, ?_⟩
  change function (domainChart.symm (domainChart p)) = function p
  rw [domainChart.left_inv hp.1]

omit [IsManifold (𝓡 2) ∞ S] in
/-- The image of a compact smooth surface has finite area. -/
theorem smooth_image_area_lt_top (data : SmoothInitialData M) {function : S → M}
    (hfunction : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ function) [CompactSpace S] :
    data.surfaceAreaMeasure (Set.range function) < ⊤ := by
  have hfinite : ∀ K : Set S, IsCompact K →
      data.surfaceAreaMeasure (function '' K) < ⊤ := by
    intro K hK
    apply hK.induction_on (p := fun A => data.surfaceAreaMeasure (function '' A) < ⊤)
    · simp
    · intro first second hsubset hfinite
      exact (measure_mono (image_mono hsubset)).trans_lt hfinite
    · intro first second hfirst hsecond
      rw [image_union]
      exact measure_union_le _ _ |>.trans_lt (ENNReal.add_lt_top.mpr ⟨hfirst, hsecond⟩)
    · intro point hpoint
      obtain ⟨neighborhood, hneighborhood, hfinite⟩ := data.exists_finiteArea_image_nhds hfunction point
      exact ⟨neighborhood, nhdsWithin_le_nhds hneighborhood, hfinite⟩
  simpa only [image_univ] using hfinite univ isCompact_univ


end SmoothInitialData

namespace EmbeddedSurface

def area (surface : EmbeddedSurface M S) (data : SmoothInitialData M) : ℝ≥0∞ :=
  data.surfaceAreaMeasure (Set.range surface.map)

theorem area_timeReverse (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    surface.area data.timeReverse = surface.area data := rfl

theorem area_eq_of_range_eq {S' : Type*} [TopologicalSpace S'] [ChartedSpace SurfacePoint S']
    [IsManifold (𝓡 2) ∞ S'] (first : EmbeddedSurface M S) (second : EmbeddedSurface M S')
    (data : SmoothInitialData M) (hrange : Set.range first.map = Set.range second.map) :
    first.area data = second.area data := by
  unfold area
  rw [hrange]

theorem area_le_of_range_subset {S' : Type*} [TopologicalSpace S'] [ChartedSpace SurfacePoint S']
    [IsManifold (𝓡 2) ∞ S'] (first : EmbeddedSurface M S) (second : EmbeddedSurface M S')
    (data : SmoothInitialData M) (hrange : Set.range first.map ⊆ Set.range second.map) :
    first.area data ≤ second.area data := measure_mono hrange

theorem area_eq_zero_of_isEmpty (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    [IsEmpty S] : surface.area data = 0 := by
  rw [area, Set.range_eq_empty surface.map, measure_empty]

theorem area_lt_top_of_finite_lipschitz_cover (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {ι : Type*} [Fintype ι]
    (parameterizations : ι → SurfacePoint → M) (domains : ι → Set SurfacePoint)
    (constants : ι → ℝ≥0) :
    letI : EMetricSpace M := data.metricEMetricSpace
    (∀ i, LipschitzOnWith (constants i) (parameterizations i) (domains i)) →
    (∀ i, volume (domains i) < ⊤) →
    Set.range surface.map ⊆ ⋃ i, parameterizations i '' domains i → surface.area data < ⊤ := by
  let : EMetricSpace M := data.metricEMetricSpace
  intro hlipschitz hvolume hcover
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hpiece (i : ι) : data.surfaceAreaMeasure (parameterizations i '' domains i) < ⊤ := by
    change GeometricMeasure.ofDimension 2 M (parameterizations i '' domains i) < ⊤
    apply (GeometricMeasure.lipschitzOn_image_le 2 (hlipschitz i)).trans_lt
    rw [GeometricMeasure.euclidean_eq_volume]
    exact ENNReal.mul_lt_top (by finiteness) (hvolume i)
  calc
    surface.area data ≤ data.surfaceAreaMeasure (⋃ i, parameterizations i '' domains i) :=
      measure_mono hcover
    _ ≤ ∑ i, data.surfaceAreaMeasure (parameterizations i '' domains i) := measure_iUnion_fintype_le _ _
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun i _ => hpiece i

/-- A smooth surface has a finite-area image in a neighborhood of each point. -/
theorem exists_finiteArea_nhds (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (point : S) : ∃ neighborhood ∈ 𝓝 point,
      data.surfaceAreaMeasure (surface.map '' neighborhood) < ⊤ := by
  exact data.exists_finiteArea_image_nhds surface.smoothEmbedding.contMDiff point

/-- Compact embedded surfaces have finite area for the original metric. -/
theorem area_lt_top (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    [CompactSpace S] : surface.area data < ⊤ := by
  exact data.smooth_image_area_lt_top surface.smoothEmbedding.contMDiff

def realArea (surface : EmbeddedSurface M S) (data : SmoothInitialData M) : ℝ :=
  (surface.area data).toReal

theorem realArea_nonneg (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    0 ≤ surface.realArea data := ENNReal.toReal_nonneg

theorem ofReal_realArea (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    [CompactSpace S] : ENNReal.ofReal (surface.realArea data) = surface.area data :=
  ENNReal.ofReal_toReal (surface.area_lt_top data).ne

theorem realArea_timeReverse (surface : EmbeddedSurface M S) (data : SmoothInitialData M) :
    surface.realArea data.timeReverse = surface.realArea data := rfl

end EmbeddedSurface

end

end JSPPenrose
