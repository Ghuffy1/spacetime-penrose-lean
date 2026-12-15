module

public import JSPPenrose.IntrinsicPhysicalBoundaryGreen
public import JSPPenrose.SurfacePartitionIntegral

/-!
The scalar Green identity for a compactly supported test on the whole
original manifold. A finite chart partition keeps the physical boundary term.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance compactScalarGreenMeasurableSpace : MeasurableSpace M := borel M
local instance compactScalarGreenBorelSpace : BorelSpace M := ⟨rfl⟩

theorem scalarGreenIntegrand_sum (data : SmoothInitialData M) {index : Type*} [Fintype index]
    (function : M → ℝ) (tests : index → M → ℝ)
    (htests : ∀ i, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (tests i)) (point : M) :
    data.scalarGreenIntegrand function (fun other => ∑ i, tests i other) point =
      ∑ i, data.scalarGreenIntegrand function (tests i) point := by
  simp only [scalarGreenIntegrand]
  rw [mvfderiv_finset_sum Finset.univ tests point (fun i _ => htests i)]
  simp only [sum_apply, Finset.sum_mul, Finset.sum_add_distrib]

theorem integral_scalarGreenIntegrand_compact_test (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (function test : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (htest : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ test) (hsupport : HasCompactSupport test) :
    Integrable (data.scalarGreenIntegrand function test) data.volume ∧
      IntegrableOn (fun point => test point * data.originalBoundaryOutwardFluxDensity function point)
        ((𝓡∂ 3).boundary M) data.surfaceAreaMeasure ∧
      (∫ point, data.scalarGreenIntegrand function test point ∂data.volume) =
        ∫ point in (𝓡∂ 3).boundary M,
          test point * data.originalBoundaryOutwardFluxDensity function point ∂data.surfaceAreaMeasure := by
  classical
  letI : SigmaCompactSpace M := endChart.sigmaCompactSpace
  let source (center : M) : Set M := if (𝓡∂ 3).IsBoundaryPoint center then
    (extChartAt (𝓡∂ 3) center).source else (interiorSmoothCoordinateChart center).chart.source
  have hopen (center : M) : IsOpen (source center) := by
    dsimp only [source]
    split_ifs
    · exact isOpen_extChartAt_source center
    · exact (interiorSmoothCoordinateChart center).chart.open_source
  have hcenter (center : M) : center ∈ source center := by
    dsimp only [source]
    split_ifs with hboundary
    · exact mem_extChartAt_source center
    · exact mem_interiorSmoothCoordinateChart_source
        (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint center).mpr hboundary)
  obtain ⟨indices, hcover⟩ := hsupport.elim_finite_subcover source hopen (by
    intro point _
    exact mem_iUnion.mpr ⟨point, hcenter point⟩)
  have hfiniteCover : tsupport test ⊆ ⋃ center : indices, source center.val := by
    intro point hpoint
    obtain ⟨center, hmem, hpoint⟩ := mem_iUnion₂.mp (hcover hpoint)
    exact mem_iUnion.mpr ⟨⟨center, hmem⟩, hpoint⟩
  obtain ⟨partition, hsubordinate⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3)
    (isClosed_tsupport test) (fun center : indices => source center.val)
      (fun center => hopen center.val) hfiniteCover
  let tests (center : indices) (point : M) := partition center point * test point
  have htests (center : indices) : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (tests center) :=
    (partition center).contMDiff.mul htest
  have htestSupport (center : indices) : HasCompactSupport (tests center) :=
    hsupport.mul_left
  have htestSource (center : indices) : tsupport (tests center) ⊆ source center.val :=
    tsupport_mul_subset_left.trans (hsubordinate center)
  have hsumTests : (fun point => ∑ center, tests center point) = test := by
    funext point
    by_cases hp : point ∈ tsupport test
    · have hone : ∑ center : indices, partition center point = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using partition.sum_eq_one hp
      simp only [tests, ← Finset.sum_mul, hone, one_mul]
    · simp only [tests, image_eq_zero_of_notMem_tsupport hp, mul_zero, Finset.sum_const_zero]
  have hlocal (center : indices) :
      (∫ point, data.scalarGreenIntegrand function (tests center) point ∂data.volume) =
        ∫ point in (𝓡∂ 3).boundary M, tests center point *
          data.originalBoundaryOutwardFluxDensity function point ∂data.surfaceAreaMeasure := by
    by_cases hb : (𝓡∂ 3).IsBoundaryPoint center.val
    · let boundaryPoint : BoundaryPoint M := ⟨center.val, hb⟩
      exact (BoundaryPoint.integral_scalarGreenIntegrand_boundary boundaryPoint data endChart
        function (tests center) hfunction (htests center) (htestSupport center)
        (by simpa only [source, if_pos hb] using htestSource center)).2.2
    · have hsourceInterior : ∀ point ∈ (interiorSmoothCoordinateChart center.val).chart.source,
          (𝓡∂ 3).IsInteriorPoint point := fun point hp => interiorEuclideanChart_source_subset_interior center.val hp
      have hs : tsupport (tests center) ⊆ (interiorSmoothCoordinateChart center.val).chart.source := by
        simpa only [source, if_neg hb] using htestSource center
      have hzero := (interiorSmoothCoordinateChart center.val).integral_scalarGreenIntegrand_eq_zero
        data hsourceInterior function (tests center) hfunction (htests center) (htestSupport center) hs
      rw [hzero]
      symm
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro point hp
      have hout : point ∉ tsupport (tests center) := by
        intro hin
        exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint point).mp (hsourceInterior point (hs hin)) hp
      simp only [image_eq_zero_of_notMem_tsupport hout, zero_mul]
  have hbulk (center : indices) : Integrable (data.scalarGreenIntegrand function (tests center)) data.volume :=
    (data.continuous_integrableOn_compact
      (data.scalarGreenIntegrand_continuous hfunction (htests center))
        (htestSupport center)).integrable_of_forall_notMem_eq_zero
        (fun point hp => data.scalarGreenIntegrand_eq_zero_of_notMem_tsupport function (tests center) hp)
  have hboundary (center : indices) : IntegrableOn (fun point => tests center point *
      data.originalBoundaryOutwardFluxDensity function point) ((𝓡∂ 3).boundary M) data.surfaceAreaMeasure :=
    IntegrableOn.continuousOn_mul (htests center).continuous.continuousOn
      (data.originalBoundaryOutwardFluxDensity_integrable function hfunction) data.compact_boundary
  have hsumIntegrands : (fun point => ∑ center,
      data.scalarGreenIntegrand function (tests center) point) = data.scalarGreenIntegrand function test := by
    funext point
    rw [← data.scalarGreenIntegrand_sum function tests htests point, hsumTests]
  have hsumBoundary : (fun point => ∑ center, tests center point *
      data.originalBoundaryOutwardFluxDensity function point) =
        fun point => test point * data.originalBoundaryOutwardFluxDensity function point := by
    funext point
    rw [← Finset.sum_mul, congrFun hsumTests point]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsumIntegrands]
    exact integrable_finsetSum Finset.univ (fun center _ => hbulk center)
  · rw [← hsumBoundary]
    exact integrable_finsetSum Finset.univ (fun center _ => hboundary center)
  · rw [← hsumIntegrands, integral_finsetSum Finset.univ (fun center _ => hbulk center)]
    simp_rw [hlocal]
    rw [← integral_finsetSum Finset.univ (fun center _ => hboundary center), hsumBoundary]

end

end JSPPenrose.SmoothInitialData
