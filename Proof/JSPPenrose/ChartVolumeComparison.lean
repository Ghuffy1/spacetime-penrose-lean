module

public import JSPPenrose.RiemannianLipschitz
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
Two-sided local comparison of intrinsic volume with coordinate Lebesgue measure.
The comparison follows from actual metric estimates for both chart directions.
-/

@[expose] public section

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ENNReal NNReal Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

local instance chartVolumeMeasurableSpace : MeasurableSpace M := borel M
local instance chartVolumeBorelSpace : BorelSpace M := ⟨rfl⟩
local instance chartVolumeLocallyCompactSpace : LocallyCompactSpace M :=
  Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)

set_option backward.isDefEq.respectTransparency false in
/-- Intrinsic and coordinate volumes bound each other on a chart neighborhood. -/
theorem local_volume_comparison (data : SmoothInitialData M) (x : M) :
    ∃ forward > (0 : ℝ≥0), ∃ inverse > (0 : ℝ≥0), ∃ u ∈ 𝓝 x,
      u ⊆ (extChartAt (𝓡∂ 3) x).source ∧
      ∀ s ⊆ u,
        MeasureTheory.volume ((extChartAt (𝓡∂ 3) x) '' s) ≤
            (forward : ℝ≥0∞) ^ (3 : ℝ) * data.volume s ∧
        data.volume s ≤ (inverse : ℝ≥0∞) ^ (3 : ℝ) *
            MeasureTheory.volume ((extChartAt (𝓡∂ 3) x) '' s) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := data.metricEMetricSpace
  obtain ⟨forward, hforward, inverse, hinverse, u, hu, hsource, hforwardLip, hinverseLip⟩ :=
    RiemannianVolume.extChart_bilipschitz_nhds (I := 𝓡∂ 3) x
  refine ⟨forward, hforward, inverse, hinverse, u, hu, hsource, ?_⟩
  intro s hs
  have hforwardMeasure := GeometricMeasure.lipschitzOn_image_le 3 (hforwardLip.mono hs)
  have hinverseMeasure := GeometricMeasure.lipschitzOn_image_le 3
    (hinverseLip.mono (image_mono hs))
  have hinverseImage : (extChartAt (𝓡∂ 3) x).symm ''
      ((extChartAt (𝓡∂ 3) x) '' s) = s :=
    (extChartAt (𝓡∂ 3) x).symm_image_image_of_subset_source (hs.trans hsource)
  rw [hinverseImage] at hinverseMeasure
  have hvolume : GeometricMeasure.ofDimension 3 M = data.volume := rfl
  rw [hvolume] at hforwardMeasure hinverseMeasure
  constructor
  · simpa only [GeometricMeasure.euclidean_eq_volume, Nat.cast_ofNat] using hforwardMeasure
  · simpa only [GeometricMeasure.euclidean_eq_volume, Nat.cast_ofNat] using hinverseMeasure

set_option backward.isDefEq.respectTransparency false in
/-- Coordinate-null sets are exactly intrinsic-volume-null sets locally. -/
theorem local_volume_null_iff (data : SmoothInitialData M) (x : M) :
    ∃ u ∈ 𝓝 x, u ⊆ (extChartAt (𝓡∂ 3) x).source ∧
      ∀ s ⊆ u, data.volume s = 0 ↔
        MeasureTheory.volume ((extChartAt (𝓡∂ 3) x) '' s) = 0 := by
  obtain ⟨forward, _, inverse, _, u, hu, hsource, hcomparison⟩ :=
    data.local_volume_comparison x
  refine ⟨u, hu, hsource, ?_⟩
  intro s hs
  constructor
  · intro hzero
    apply le_antisymm _ zero_le
    simpa only [hzero, mul_zero] using (hcomparison s hs).1
  · intro hzero
    apply le_antisymm _ zero_le
    simpa only [hzero, mul_zero] using (hcomparison s hs).2

/-- The coordinate hyperplane representing the model boundary has zero volume. -/
theorem coordinateBoundary_volume_zero :
    MeasureTheory.volume {z : SpatialPoint | z 0 = 0} = 0 := by
  let evaluation : SpatialPoint →ₗ[ℝ] ℝ :=
    PiLp.projₗ (𝕜 := ℝ) (β := fun _ : SpatialIndex => ℝ) 2 0
  have hproper : evaluation.ker ≠ ⊤ := by
    intro htop
    have hmem : spatialDirection 0 ∈ evaluation.ker := by simp [htop]
    have hzero := LinearMap.mem_ker.mp hmem
    norm_num [evaluation, PiLp.projₗ, spatialDirection] at hzero
  have hzero := Measure.addHaar_submodule MeasureTheory.volume evaluation.ker hproper
  have hset : {z : SpatialPoint | z 0 = 0} = (evaluation.ker : Set SpatialPoint) := by
    ext z
    simp [evaluation, PiLp.projₗ, LinearMap.mem_ker]
  rw [hset]
  exact hzero

omit [T2Space M] in
set_option backward.isDefEq.respectTransparency false in
/-- Every chart carries boundary points into the boundary coordinate hyperplane. -/
theorem boundary_coordinate_zero (x y : M)
    (hy : y ∈ (extChartAt (𝓡∂ 3) x).source) (hboundary : y ∈ (𝓡∂ 3).boundary M) :
    (extChartAt (𝓡∂ 3) x y) 0 = 0 := by
  have hyChart : y ∈ (chartAt (EuclideanHalfSpace 3) x).source := by
    simpa only [extChartAt_source] using hy
  have hnonneg : 0 ≤ (extChartAt (𝓡∂ 3) x y) 0 := by
    have hrange := extChartAt_target_subset_range x ((extChartAt (𝓡∂ 3) x).map_source hy)
    simpa only [range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq] using hrange
  have hnot : ¬ 0 < (extChartAt (𝓡∂ 3) x y) 0 := by
    intro hpositive
    have hin : extChartAt (𝓡∂ 3) x y ∈ interior (range (𝓡∂ 3)) := by
      simpa only [interior_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq] using hpositive
    have htarget := (chartAt (EuclideanHalfSpace 3) x).mem_interior_extend_target
      ((chartAt (EuclideanHalfSpace 3) x).map_source hyChart) hin
    have hinside : (𝓡∂ 3).IsInteriorPoint y :=
      ((𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
        (chart_mem_atlas (EuclideanHalfSpace 3) x) hyChart).mpr htarget
    exact ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint y).mp hboundary hinside
  exact le_antisymm (le_of_not_gt hnot) hnonneg

/-- The entire manifold boundary has zero three-dimensional intrinsic volume. -/
theorem volume_boundary (data : SmoothInitialData M) (endChart : AsymptoticEnd M) :
    data.volume ((𝓡∂ 3).boundary M) = 0 := by
  let : SecondCountableTopology M := endChart.secondCountableTopology
  apply measure_null_of_locally_null
  intro x hx
  obtain ⟨u, hu, hsource, hnull⟩ := data.local_volume_null_iff x
  refine ⟨u ∩ (𝓡∂ 3).boundary M,
    inter_mem (nhdsWithin_le_nhds hu) self_mem_nhdsWithin, ?_⟩
  apply (hnull _ inter_subset_left).mpr
  apply measure_mono_null _ coordinateBoundary_volume_zero
  rintro z ⟨y, hy, rfl⟩
  exact boundary_coordinate_zero x y (hsource hy.1) hy.2

set_option backward.isDefEq.respectTransparency false in
/-- Restricting intrinsic volume to the manifold interior preserves the measure. -/
theorem volume_restrict_interior (data : SmoothInitialData M) (endChart : AsymptoticEnd M) :
    data.volume.restrict ((𝓡∂ 3).interior M) = data.volume := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  simpa only [← Set.mem_compl_iff, (𝓡∂ 3).compl_interior, Set.ofPred_mem_eq] using
    data.volume_boundary endChart

end

end JSPPenrose.SmoothInitialData
