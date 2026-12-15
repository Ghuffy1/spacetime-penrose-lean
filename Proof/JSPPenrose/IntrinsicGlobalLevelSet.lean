module

public import JSPPenrose.IntrinsicLocalLevelSet
public import JSPPenrose.ChartVolumeComparison

/-!
The completed intrinsic gradient magnitude vanishes almost everywhere on
every value level. Local coordinate weak derivatives give the Euclidean
level-set identity. Actual local volume equivalence transports each null
set back to the manifold. Second countability and the null physical
boundary then give the global statement.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal
open EllipticPdes.Sobolev

namespace JSPPenrose.ManifoldMixedGraph

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance globalLevelSetMeasurableSpace : MeasurableSpace M := borel M
local instance globalLevelSetBorelSpace : BorelSpace M := ⟨rfl⟩

theorem IntrinsicH1.gradientMagnitude_zero_on_level
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (endChart : AsymptoticEnd M) (function : IntrinsicH1 data domain hcompact) (level : ℝ) :
    ∀ᵐ point ∂data.volume, IntrinsicH1.valueMap data hcompact function point = level →
      IntrinsicH1.gradientMagnitude data hcompact function point = 0 := by
  letI : SecondCountableTopology M := endChart.secondCountableTopology
  let bad : Set M := {point | IntrinsicH1.valueMap data hcompact function point = level ∧
    IntrinsicH1.gradientMagnitude data hcompact function point ≠ 0}
  have hinteriorNull : data.volume (bad ∩ (𝓡∂ 3).interior M) = 0 := by
    apply measure_null_of_locally_null
    intro center hcenter
    let chart := interiorSmoothCoordinateChart center
    obtain ⟨radius, hradius, htarget, inverse, hinverse, hinverseEq, measureBound, hmeasureBound,
      hdomination, localGraph, hgraph, _hvalueClass, hvalue, _hweak, _constant,
      _hconstant, _hbound⟩ :=
        IntrinsicH1.exists_interior_local_coordinate_map data hcompact center hcenter.2
    have hlocal := IntrinsicH1.gradientMagnitude_zero_on_local_level data hcompact chart
      (chart.chart center) radius hradius htarget inverse hinverse hinverseEq
      measureBound hmeasureBound hdomination localGraph hgraph hvalue function level
    let coordinateBad : Set SpatialPoint := {point |
      IntrinsicH1.valueMap data hcompact function (chart.chart.symm point) = level ∧
      IntrinsicH1.gradientMagnitude data hcompact function (chart.chart.symm point) ≠ 0}
    have hcoordinateNull : (volume.restrict (ball (chart.chart center) radius)) coordinateBad = 0 := by
      simpa only [ae_iff, not_imp, not_forall, coordinateBad] using hlocal
    obtain ⟨volumeNeighborhood, hvolumeNeighborhood, hvolumeSource, hvolumeNull⟩ :=
      data.local_volume_null_iff center
    let coordinateNeighborhood := chart.chart.source ∩ chart.chart ⁻¹' ball (chart.chart center) radius
    have hcoordinateOpen : IsOpen coordinateNeighborhood := chart.chart.isOpen_inter_preimage isOpen_ball
    have hsourceCenter : center ∈ chart.chart.source :=
      mem_interiorSmoothCoordinateChart_source hcenter.2
    have hcenterNeighborhood : center ∈ coordinateNeighborhood :=
      ⟨hsourceCenter, mem_ball_self hradius⟩
    let localBad := volumeNeighborhood ∩ coordinateNeighborhood ∩ (bad ∩ (𝓡∂ 3).interior M)
    have hlocalBadNull : data.volume localBad = 0 := by
      apply (hvolumeNull localBad (fun _ hp => hp.1.1)).mpr
      have himageSubset : chart.chart '' localBad ⊆
          coordinateBad ∩ ball (chart.chart center) radius := by
        rintro point ⟨original, horiginal, rfl⟩
        have hinverseIdentity : chart.chart.symm (chart.chart original) = original :=
          chart.chart.left_inv horiginal.1.2.1
        refine ⟨?_, horiginal.1.2.2⟩
        change IntrinsicH1.valueMap data hcompact function (chart.chart.symm (chart.chart original)) = level ∧
          IntrinsicH1.gradientMagnitude data hcompact function (chart.chart.symm (chart.chart original)) ≠ 0
        rw [hinverseIdentity]
        exact horiginal.2.1
      have hnull : MeasureTheory.volume (coordinateBad ∩ ball (chart.chart center) radius) = 0 := by
        rw [Measure.restrict_apply₀' isOpen_ball.measurableSet.nullMeasurableSet] at hcoordinateNull
        exact hcoordinateNull
      have hchartNull : MeasureTheory.volume (chart.chart '' localBad) = 0 :=
        measure_mono_null himageSubset hnull
      simpa only [chart, interiorSmoothCoordinateChart, interiorEuclideanChart_coe] using hchartNull
    refine ⟨localBad, ?_, hlocalBadNull⟩
    exact inter_mem
      (inter_mem (nhdsWithin_le_nhds hvolumeNeighborhood)
        (nhdsWithin_le_nhds (hcoordinateOpen.mem_nhds hcenterNeighborhood))) self_mem_nhdsWithin
  have hboundaryNull : data.volume (bad ∩ (𝓡∂ 3).boundary M) = 0 :=
    measure_mono_null inter_subset_right (data.volume_boundary endChart)
  have hbadSubset : bad ⊆ (bad ∩ (𝓡∂ 3).interior M) ∪ (bad ∩ (𝓡∂ 3).boundary M) := by
    intro point hpoint
    by_cases hint : (𝓡∂ 3).IsInteriorPoint point
    · exact Or.inl ⟨hpoint, hint⟩
    · exact Or.inr ⟨hpoint, (𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint point |>.mpr hint⟩
  have hbadNull : data.volume bad = 0 := measure_mono_null hbadSubset
    (measure_union_null hinteriorNull hboundaryNull)
  simpa only [ae_iff, not_imp, not_forall, bad] using hbadNull

end JSPPenrose.ManifoldMixedGraph
