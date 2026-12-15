module

public import JSPPenrose.WallExteriorAtlas

/-!
Smooth maps with image in the positive side lift smoothly into the
retained manifold on their original domains of definition.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WallExterior

noncomputable section

open Bundle Filter Function Manifold Set
open scoped Classical ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  (function : M → ℝ)
  (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
  (hinterior : Side function)
  (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)
  {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

theorem lift_smoothWithinAt (map : X → Retained function) {region : Set X} {point : X}
    (hmap : ContMDiffWithinAt I (𝓡∂ 3) ∞ (fun point => (map point).val) region point)
    (hpositive : 0 < function (map point).val) :
    letI := chartedSpace function hsmooth hinterior hregular
    ContMDiffWithinAt I (𝓡∂ 3) ∞ map region point := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  let center := map point
  let localChart := adaptedChart function hsmooth hinterior hregular center
  let exterior := exteriorChart function hsmooth hinterior hregular center
  let coordinate := localChart.coordinates.chart center.val
  have hsource : center ∈ exterior.source := localChart.mem_source
  have hcoordinate : coordinate ∈ localChart.coordinates.chart.target :=
    localChart.coordinates.chart.map_source localChart.mem_source
  have hcoordinatePositive : 0 < coordinate 0 :=
    (localChart.positive_iff center.val localChart.mem_source).mpr hpositive
  have hrange : coordinate ∈ interior (range (𝓡∂ 3)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hcoordinatePositive
  have hmodel : ContMDiffAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞ (𝓡∂ 3).symm coordinate :=
    ((𝓡∂ 3).contMDiffOn_symm coordinate (interior_subset hrange)).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hrange)
  have hforward : ContMDiffWithinAt I 𝓘(ℝ, SpatialPoint) ∞
      (fun point => localChart.coordinates.chart (map point).val) region point :=
    ((localChart.coordinates.chart_smooth center.val localChart.mem_source).contMDiffAt
      (localChart.coordinates.open_source.mem_nhds localChart.mem_source)).comp_contMDiffWithinAt
        point hmap
  have hhalfspace := hmodel.comp_contMDiffWithinAt point hforward
  have hbase : exterior center = (𝓡∂ 3).symm coordinate := rfl
  have htarget : (𝓡∂ 3).symm coordinate ∈ exterior.target := by
    rw [← hbase]
    exact exterior.map_source hsource
  have hbackward : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ exterior.symm
      ((𝓡∂ 3).symm coordinate) :=
    (contMDiffOn_chart_symm (I := 𝓡∂ 3) (n := ∞) (x := center)).contMDiffAt
      (exterior.open_target.mem_nhds htarget)
  have hinducing : Topology.IsInducing (Subtype.val : Retained function → M) := by
    change Topology.IsInducing (Subtype.val : {point : M // point ∈ {x | 0 ≤ function x}} → M)
    exact Topology.IsInducing.subtypeVal (t := {x | 0 ≤ function x})
  have hambient : ContinuousWithinAt (Subtype.val ∘ map) region point := by
    simpa only [Function.comp_def] using hmap.continuousWithinAt
  have hcontinuous : ContinuousWithinAt map region point :=
    hinducing.continuousWithinAt_iff.mpr hambient
  apply (hbackward.comp_contMDiffWithinAt point hhalfspace).congr_of_eventuallyEq
  · filter_upwards [hcontinuous.preimage_mem_nhdsWithin
      (exterior.open_source.mem_nhds hsource)] with other hother
    change map other = exterior.symm (exterior (map other))
    exact (exterior.left_inv hother).symm
  · change center = exterior.symm (exterior center)
    exact (exterior.left_inv hsource).symm

theorem lift_smoothOn (map : X → Retained function) (region : Set X)
    (hmap : ContMDiffOn I (𝓡∂ 3) ∞ (fun point => (map point).val) region)
    (hpositive : ∀ point ∈ region, 0 < function (map point).val) :
    letI := chartedSpace function hsmooth hinterior hregular
    ContMDiffOn I (𝓡∂ 3) ∞ map region := by
  letI := chartedSpace function hsmooth hinterior hregular
  intro point hpoint
  exact lift_smoothWithinAt function hsmooth hinterior hregular I map
    (hmap point hpoint) (hpositive point hpoint)

end

end JSPPenrose.WallExterior
