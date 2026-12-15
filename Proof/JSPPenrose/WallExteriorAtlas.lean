module

public import JSPPenrose.WallExteriorCharts
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
The exterior atlas also covers components of the old boundary that are
part of the new boundary. Smoothness of the inverse is only used within
its coordinate target.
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

@[instance_reducible]
def chartedSpace : ChartedSpace (EuclideanHalfSpace 3) (Retained function) where
  atlas := Set.range (exteriorChart function hsmooth hinterior hregular)
  chartAt := exteriorChart function hsmooth hinterior hregular
  mem_chart_source point := (adaptedChart function hsmooth hinterior hregular point).mem_source
  chart_mem_atlas point := ⟨point, rfl⟩

theorem transition_domain (first second : Retained function) :
    (𝓡∂ 3).symm ⁻¹'
        ((exteriorChart function hsmooth hinterior hregular first).symm.trans
          (exteriorChart function hsmooth hinterior hregular second)).source ∩ range (𝓡∂ 3) =
      (((adaptedChart function hsmooth hinterior hregular first).coordinates.chart.target) ∩
        (adaptedChart function hsmooth hinterior hregular first).coordinates.chart.symm ⁻¹'
          (adaptedChart function hsmooth hinterior hregular second).coordinates.chart.source) ∩
        range (𝓡∂ 3) := by
  ext coordinate
  by_cases hcoordinate : coordinate ∈ range (𝓡∂ 3)
  · have hnonnegative : 0 ≤ coordinate 0 := by
      simpa only [range_modelWithCornersEuclideanHalfSpace, mem_setOf_eq] using hcoordinate
    have hcoe : ((𝓡∂ 3).symm coordinate).val = coordinate := by
      rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hnonnegative]
    constructor
    · intro hpoint
      have hsource : ((𝓡∂ 3).symm coordinate).val ∈
            (adaptedChart function hsmooth hinterior hregular first).coordinates.chart.target ∧
          (exteriorChartInverse function hsmooth hinterior hregular first
            ((𝓡∂ 3).symm coordinate)).val ∈
            (adaptedChart function hsmooth hinterior hregular second).coordinates.chart.source := hpoint.1
      have hback := exteriorChartInverse_val function hsmooth hinterior hregular first hsource.1
      refine ⟨⟨?_, ?_⟩, hcoordinate⟩
      · simpa only [hcoe] using hsource.1
      · simpa only [Set.mem_preimage, hback, hcoe] using hsource.2
    · intro hpoint
      have htarget : ((𝓡∂ 3).symm coordinate).val ∈
          (adaptedChart function hsmooth hinterior hregular first).coordinates.chart.target := by
        simpa only [hcoe] using hpoint.1.1
      have hback := exteriorChartInverse_val function hsmooth hinterior hregular first htarget
      refine ⟨?_, hcoordinate⟩
      change ((𝓡∂ 3).symm coordinate).val ∈
          (adaptedChart function hsmooth hinterior hregular first).coordinates.chart.target ∧
        (exteriorChartInverse function hsmooth hinterior hregular first
          ((𝓡∂ 3).symm coordinate)).val ∈
          (adaptedChart function hsmooth hinterior hregular second).coordinates.chart.source
      exact ⟨htarget, by simpa only [Set.mem_preimage, hback, hcoe] using hpoint.1.2⟩
  · simp only [mem_inter_iff, hcoordinate, and_false]

theorem transition_smooth (first second : Retained function) :
    ContDiffOn ℝ ∞
      ((𝓡∂ 3) ∘
        ((exteriorChart function hsmooth hinterior hregular first).symm.trans
          (exteriorChart function hsmooth hinterior hregular second)) ∘ (𝓡∂ 3).symm)
      ((𝓡∂ 3).symm ⁻¹'
          ((exteriorChart function hsmooth hinterior hregular first).symm.trans
            (exteriorChart function hsmooth hinterior hregular second)).source ∩ range (𝓡∂ 3)) := by
  let firstChart := (adaptedChart function hsmooth hinterior hregular first).coordinates
  let secondChart := (adaptedChart function hsmooth hinterior hregular second).coordinates
  rw [transition_domain function hsmooth hinterior hregular first second]
  let region := (firstChart.chart.target ∩ firstChart.chart.symm ⁻¹' secondChart.chart.source) ∩ range (𝓡∂ 3)
  have hcomposition : ContMDiffOn 𝓘(ℝ, SpatialPoint) 𝓘(ℝ, SpatialPoint) ∞
      (secondChart.chart ∘ firstChart.chart.symm) region :=
    secondChart.chart_smooth.comp (firstChart.inverse_smooth.mono (fun _ h => h.1.1))
      (fun _ h => h.1.2)
  apply hcomposition.contDiffOn.congr
  intro coordinate hcoordinate
  have hnonnegative : 0 ≤ coordinate 0 := by
    simpa only [range_modelWithCornersEuclideanHalfSpace, mem_setOf_eq] using hcoordinate.2
  have hcoe : ((𝓡∂ 3).symm coordinate).val = coordinate := by
    rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hnonnegative]
  have htarget : ((𝓡∂ 3).symm coordinate).val ∈ firstChart.chart.target := by
    simpa only [hcoe] using hcoordinate.1.1
  have hback := exteriorChartInverse_val function hsmooth hinterior hregular first htarget
  have hsecond : (exteriorChartInverse function hsmooth hinterior hregular first
      ((𝓡∂ 3).symm coordinate)).val ∈ secondChart.chart.source := by
    simpa only [Set.mem_preimage, firstChart, secondChart, hback, hcoe] using hcoordinate.1.2
  change (exteriorChart function hsmooth hinterior hregular second
    (exteriorChartInverse function hsmooth hinterior hregular first
      ((𝓡∂ 3).symm coordinate))).val = _
  rw [exteriorChart_val function hsmooth hinterior hregular second _ hsecond, hback, hcoe]
  rfl

theorem isManifold :
    letI := chartedSpace function hsmooth hinterior hregular
    IsManifold (𝓡∂ 3) ∞ (Retained function) := by
  letI := chartedSpace function hsmooth hinterior hregular
  apply isManifold_of_contDiffOn (𝓡∂ 3) ∞ (Retained function)
  rintro first second ⟨firstPoint, rfl⟩ ⟨secondPoint, rfl⟩
  exact transition_smooth function hsmooth hinterior hregular firstPoint secondPoint

theorem inclusion_smooth :
    letI := chartedSpace function hsmooth hinterior hregular
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (Subtype.val : Retained function → M) := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro center
  let localChart := (adaptedChart function hsmooth hinterior hregular center).coordinates
  let exterior := exteriorChart function hsmooth hinterior hregular center
  have hsource : center ∈ exterior.source :=
    (adaptedChart function hsmooth hinterior hregular center).mem_source
  have hc : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞
      (fun point : Retained function => (exterior point).val) exterior.source :=
    (𝓡∂ 3).contMDiff.comp_contMDiffOn
      (contMDiffOn_chart (I := 𝓡∂ 3) (n := ∞) (x := center))
  have hcomp := localChart.inverse_smooth.comp hc (fun _ h => exterior.map_source h)
  apply (hcomp.contMDiffAt (exterior.open_source.mem_nhds hsource)).congr_of_eventuallyEq
  filter_upwards [exterior.open_source.mem_nhds hsource] with point hpoint
  change point.val = localChart.chart.symm ((exterior point).val)
  rw [exteriorChart_val function hsmooth hinterior hregular center point hpoint,
    localChart.chart.left_inv hpoint]

theorem inclusion_differential_injective :
    letI := chartedSpace function hsmooth hinterior hregular
    ∀ point : Retained function,
      Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point) := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  intro point
  let localChart := (adaptedChart function hsmooth hinterior hregular point).coordinates
  let exterior := exteriorChart function hsmooth hinterior hregular point
  have hsource : point ∈ exterior.source :=
    (adaptedChart function hsmooth hinterior hregular point).mem_source
  have hlocal := (localChart.chart_smooth point.val hsource).contMDiffAt
    (localChart.open_source.mem_nhds hsource)
  have hinclusion := (inclusion_smooth function hsmooth hinterior hregular).mdifferentiable (by simp) point
  have hchain := mfderiv_comp point (hlocal.mdifferentiableAt (by simp)) hinclusion
  have hchart := mdifferentiable_chart (I := 𝓡∂ 3) point
  have hextended := mfderiv_comp point (𝓡∂ 3).mdifferentiableAt (hchart.mdifferentiableAt hsource)
  rw [(𝓡∂ 3).hasMFDerivAt.mfderiv] at hextended
  change @Eq (SpatialPoint →L[ℝ] SpatialPoint)
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint)
      (fun other : Retained function => (exterior other).val) point)
    ((ContinuousLinearMap.id ℝ SpatialPoint).comp
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) exterior point)) at hextended
  simp only [ContinuousLinearMap.id_comp] at hextended
  have hidentity : (fun point : Retained function => (exterior point).val) =ᶠ[𝓝 point]
      (localChart.chart ∘ (Subtype.val : Retained function → M)) := by
    filter_upwards [exterior.open_source.mem_nhds hsource] with other hother
    exact exteriorChart_val function hsmooth hinterior hregular point other hother
  have hderivative := hidentity.mfderiv_eq (I := 𝓡∂ 3) (I' := 𝓘(ℝ, SpatialPoint))
  change @Eq (SpatialPoint →L[ℝ] SpatialPoint)
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint)
      (fun other : Retained function => (exterior other).val) point)
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint)
      (localChart.chart ∘ (Subtype.val : Retained function → M)) point) at hderivative
  change @Eq (SpatialPoint →L[ℝ] SpatialPoint)
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint)
      (localChart.chart ∘ (Subtype.val : Retained function → M)) point)
    ((mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) localChart.chart point.val).comp
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point)) at hchain
  have hcomposition : @Eq (SpatialPoint →L[ℝ] SpatialPoint)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) exterior point)
      ((mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) localChart.chart point.val).comp
        (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point)) :=
    hextended.symm.trans (hderivative.trans hchain)
  intro first second hequal
  apply hchart.mfderiv_injective hsource
  have htransformed := congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) localChart.chart point.val) hequal
  change ((mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) localChart.chart point.val).comp
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point)) first =
    ((mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) localChart.chart point.val).comp
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) (Subtype.val : Retained function → M) point)) second at htransformed
  rw [← hcomposition] at htransformed
  exact htransformed

theorem isBoundaryPoint_iff (point : Retained function) :
    letI := chartedSpace function hsmooth hinterior hregular
    (𝓡∂ 3).IsBoundaryPoint point ↔ function point.val = 0 := by
  letI := chartedSpace function hsmooth hinterior hregular
  let localChart := adaptedChart function hsmooth hinterior hregular point
  change (exteriorChart function hsmooth hinterior hregular point point).val ∈
    frontier (range (𝓡∂ 3)) ↔ function point.val = 0
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (exteriorChart function hsmooth hinterior hregular point point).val 0 ↔ _
  rw [exteriorChart_val function hsmooth hinterior hregular point point localChart.mem_source]
  have hnonnegative := (localChart.nonnegative_iff point.val localChart.mem_source).mpr point.property
  have hpositive := localChart.positive_iff point.val localChart.mem_source
  constructor
  · intro hzero
    apply le_antisymm _ point.property
    apply le_of_not_gt
    intro hvalue
    have := hpositive.mpr hvalue
    linarith
  · intro hzero
    have hnonpositive : localChart.coordinates.chart point.val 0 ≤ 0 := by
      apply le_of_not_gt
      intro hvalue
      have := hpositive.mp hvalue
      linarith
    exact (le_antisymm hnonpositive hnonnegative).symm

theorem isInteriorPoint_iff (point : Retained function) :
    letI := chartedSpace function hsmooth hinterior hregular
    (𝓡∂ 3).IsInteriorPoint point ↔ 0 < function point.val := by
  letI := chartedSpace function hsmooth hinterior hregular
  rw [(𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint point,
    isBoundaryPoint_iff function hsmooth hinterior hregular point]
  exact ⟨fun h => lt_of_le_of_ne point.property (Ne.symm h), fun h => ne_of_gt h⟩

theorem boundary_eq :
    letI := chartedSpace function hsmooth hinterior hregular
    (𝓡∂ 3).boundary (Retained function) = {point | function point.val = 0} := by
  letI := chartedSpace function hsmooth hinterior hregular
  ext point
  exact isBoundaryPoint_iff function hsmooth hinterior hregular point

theorem boundary_compact (hcompact : IsCompact {point : M | function point = 0}) :
    letI := chartedSpace function hsmooth hinterior hregular
    IsCompact ((𝓡∂ 3).boundary (Retained function)) := by
  letI := chartedSpace function hsmooth hinterior hregular
  rw [boundary_eq function hsmooth hinterior hregular]
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have hequality : (Subtype.val : Retained function → M) '' {point | function point.val = 0} =
      {point : M | function point = 0} := by
    ext point
    constructor
    · rintro ⟨point, hzero, rfl⟩
      exact hzero
    · intro hzero
      exact ⟨(⟨point, hzero.ge⟩ : Retained function), hzero, rfl⟩
  rwa [hequality]

theorem lift_smooth_at
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    (map : X → Retained function) {point : X}
    (hmap : ContMDiffAt I (𝓡∂ 3) ∞ (fun point => (map point).val) point)
    (hpositive : 0 < function (map point).val) :
    letI := chartedSpace function hsmooth hinterior hregular
    ContMDiffAt I (𝓡∂ 3) ∞ map point := by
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
  have hforward : ContMDiffAt I 𝓘(ℝ, SpatialPoint) ∞
      (fun point => localChart.coordinates.chart (map point).val) point :=
    ((localChart.coordinates.chart_smooth center.val localChart.mem_source).contMDiffAt
      (localChart.coordinates.open_source.mem_nhds localChart.mem_source)).comp point hmap
  have hhalfspace := hmodel.comp point hforward
  have hbase : exterior center = (𝓡∂ 3).symm coordinate := rfl
  have htarget : (𝓡∂ 3).symm coordinate ∈ exterior.target := by
    rw [← hbase]
    exact exterior.map_source hsource
  have hbackward : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ exterior.symm
      ((𝓡∂ 3).symm coordinate) :=
    (contMDiffOn_chart_symm (I := 𝓡∂ 3) (n := ∞) (x := center)).contMDiffAt
      (exterior.open_target.mem_nhds htarget)
  have hcontinuous : ContinuousAt map point :=
    ((Topology.IsInducing.subtypeVal (t := {other : M | 0 ≤ function other})).continuousAt_iff
      (f := map)).mpr hmap.continuousAt
  apply (hbackward.comp point hhalfspace).congr_of_eventuallyEq
  filter_upwards [hcontinuous.preimage_mem_nhds (exterior.open_source.mem_nhds hsource)]
    with other hother
  change map other = exterior.symm (exterior (map other))
  exact (exterior.left_inv hother).symm

theorem lift_smooth
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    (map : X → Retained function)
    (hmap : ContMDiff I (𝓡∂ 3) ∞ (fun point => (map point).val))
    (hpositive : ∀ point, 0 < function (map point).val) :
    letI := chartedSpace function hsmooth hinterior hregular
    ContMDiff I (𝓡∂ 3) ∞ map := by
  letI := chartedSpace function hsmooth hinterior hregular
  intro point
  exact lift_smooth_at function hsmooth hinterior hregular I map (hmap point) (hpositive point)

end

end JSPPenrose.WallExterior
