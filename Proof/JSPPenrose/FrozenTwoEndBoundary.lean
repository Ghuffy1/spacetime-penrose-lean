import JSPPenrose.FrozenInteriorChart
import JSPPenrose.BoundedUpperWeightedSphereC1
import JSPPenrose.WeightedWithinDriftRegularity
import JSPPenrose.SmoothCoordinateWithinPrincipal
import JSPPenrose.WithinProfileCoefficient
import ClosedFrozenProfile

/-! C¹ and Hölder estimates for the original frozen variational
equation in the interior and at either Dirichlet face of the prepared double. -/
open JSPPenrose.NeumannReflection
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section
set_option maxHeartbeats 1400000

open Bundle Filter Manifold MeasureTheory Metric Set
open IntrinsicFixedProfileSecondMap FixedProfileJet OuterAtlas ChartComparison
open scoped Matrix.Norms.Elementwise BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance closedProfileSphereC1MeasurableSpace : MeasurableSpace M := borel M
local instance closedProfileSphereC1BorelSpace : BorelSpace M := ⟨rfl⟩

theorem frozen_chart_on_prepared_cut (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T)
    (p : M)
    (hcompact : IsCompact (closure (interior (twoEndTruncation c b R T))))
    (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
    (homotopy delta capillarity epsilon penaltySize : ℝ)
    (sourceWeight penaltyZero penaltyOne : M → ℝ) (penalty : ℝ → ℝ)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed (twoEndTruncation c b R T))
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (twoEndTruncation c b R T))
    (hfunctionZero : ∀ point ∈ frontier (interior (twoEndTruncation c b R T)), function point = 0)
    (hsourceWeight : ContinuousOn sourceWeight (twoEndTruncation c b R T))
    (hpenaltyZero : ContinuousOn penaltyZero (twoEndTruncation c b R T))
    (hpenaltyOne : ContinuousOn penaltyOne (twoEndTruncation c b R T))
    (hpenalty : Continuous penalty)
    (coefficient : ContinuousIntrinsicWeightedCoefficient data (interior (twoEndTruncation c b R T)))
    (htensor : coefficient.tensor = principalTensor data prescribed function scale hscale)
    (hweight : coefficient.weight = conformalWeight data prescribed function scale hscale)
    (boundaryLoad : M → ℝ)
    (value : IntrinsicH1 data (interior (twoEndTruncation c b R T)) hcompact)
    (hequation : ∀ test : EnergyGenerator data (interior (twoEndTruncation c b R T)) hcompact,
      coefficient.form hcompact value test =
        -(∫ point in interior (twoEndTruncation c b R T),
          scalarLoad data prescribed function scale hscale homotopy delta capillarity epsilon
            penaltySize sourceWeight penaltyZero penaltyOne penalty point *
              (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) -
        (∫ point in interior (twoEndTruncation c b R T), data.metric.inner point
          (vectorLoad data prescribed function scale hscale homotopy point)
          (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume) -
        (∫ point in (𝓡∂ 3).boundary M, (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point *
          boundaryLoad point ∂data.surfaceAreaMeasure)) :
    p ∈ twoEndTruncation c b R T →
    FrozenChartRepresentative data (twoEndTruncation c b R T)
      (IntrinsicH1.valueMap data hcompact value) p := by
  intro hp
  let carrier := twoEndTruncation c b R T
  let domain := interior carrier
  have core := geometry.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT))
  have hclosure : closure domain = carrier := two_end_closure_interior c b geometry.disjoint R T hR hT core
  have hcarrierCompact : IsCompact carrier := isCompact_twoEndTruncation_of_one_cut c b geometry.initial
    geometry.first_exterior geometry.second_exterior
  let : SecondCountableTopology M := second_countable_of_two_end_cut c b R T hcarrierCompact
  have hunique := uniqueMDiffOn_twoEndTruncation c b geometry.disjoint R T hR hT core
  obtain ⟨withinCoefficient, hwithinTensor, hwithinWeight, hform, hsymmetric,
      hpositive, hweightPositive⟩ :=
    IntrinsicFixedProfileWithin.exists_within_profile_coefficient_of_original
      data carrier hunique prescribed function scale hscale hprescribed hfunction
      coefficient htensor hweight hcompact
  have hprincipal := IntrinsicFixedProfileWithin.principalTensor_contMDiffOn_one data carrier hunique prescribed function scale hscale hprescribed
    hfunction
  have hconformal := (IntrinsicFixedProfileWithin.scalar_fields_contMDiffOn_one data carrier hunique prescribed function scale hscale hprescribed
    hfunction).1
  let bulk := scalarLoad data prescribed function scale hscale homotopy delta capillarity epsilon
    penaltySize sourceWeight penaltyZero penaltyOne penalty
  obtain ⟨sourceBound, hsourceBound, hbulkBound⟩ :=
    IntrinsicFixedProfileWithin.exists_scalarLoad_bound_on_interior data carrier hcarrierCompact hunique
      prescribed function scale hscale homotopy delta capillarity epsilon penaltySize
      sourceWeight penaltyZero penaltyOne penalty hprescribed hfunction
      hsourceWeight hpenaltyZero hpenaltyOne hpenalty
  have hbulkContinuous : ContinuousOn bulk domain := by
    intro point hp
    have hn := mem_interior_iff_mem_nhds.mp hp
    exact (scalarLoad_continuousAt_two data prescribed function scale hscale
      homotopy delta capillarity epsilon penaltySize sourceWeight penaltyZero penaltyOne penalty
      ((hprescribed point (interior_subset hp)).contMDiffAt hn)
      ((hfunction point (interior_subset hp)).contMDiffAt hn)
      ((hsourceWeight point (interior_subset hp)).continuousAt hn)
      ((hpenaltyZero point (interior_subset hp)).continuousAt hn)
      ((hpenaltyOne point (interior_subset hp)).continuousAt hn) hpenalty).continuousWithinAt
  let withinDrift := IntrinsicFixedProfileWithin.vectorLoad
    data carrier prescribed function scale hscale homotopy
  have hwithinDrift := IntrinsicFixedProfileWithin.vectorLoad_contMDiffOn_one
    data carrier hunique prescribed function scale hscale homotopy hprescribed hfunction
  have hequationWithin (test : EnergyGenerator data domain hcompact) :
      withinCoefficient.form hcompact value test =
        -(∫ point in domain, bulk point *
          (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point ∂data.volume) -
        (∫ point in domain, data.metric.inner point (withinDrift point)
          (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume) -
        (∫ point in (𝓡∂ 3).boundary M, (EnergyGenerator.toSmooth data hcompact test : M → ℝ) point *
          boundaryLoad point ∂data.surfaceAreaMeasure) := by
    have hdriftIntegral : (∫ point in domain, data.metric.inner point (withinDrift point)
        (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume) =
        ∫ point in domain, data.metric.inner point
          (vectorLoad data prescribed function scale hscale homotopy point)
          (data.gradient (EnergyGenerator.toSmooth data hcompact test) point) ∂data.volume := by
      apply setIntegral_congr_fun isOpen_interior.measurableSet
      intro point hp
      dsimp only
      rw [show withinDrift point = vectorLoad data prescribed function scale hscale homotopy point from
        IntrinsicFixedProfileWithin.vectorLoad_eq_of_mem_interior
          data carrier prescribed function scale hscale homotopy hp]
    rw [hform, hdriftIntegral]
    exact hequation test
  have hwithinTensorC1 : ContMDiffOn (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) 1
      (fun point => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        point (withinCoefficient.tensor point)) carrier := by
    rw [hwithinTensor]
    exact hprincipal
  have hwithinWeightC1 : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 withinCoefficient.weight carrier := by
    rw [hwithinWeight]
    exact hconformal
  by_cases pin : p ∈ domain
  · exact frozen_interior_chart_of_regular_fields data (D := carrier) (domain := domain) rfl
      isOpen_interior hcompact p pin (geometry.interior p) withinCoefficient
      (hwithinTensorC1.mono interior_subset) (hwithinWeightC1.mono interior_subset)
      hsymmetric hpositive hweightPositive bulk hbulkContinuous withinDrift
      (hwithinDrift.mono interior_subset) boundaryLoad value hequationWithin
  have frontierPoint : p ∈ frontier carrier := ⟨subset_closure hp,pin⟩
  obtain ⟨chart, outerRadius, houter, hcenterSource, hcenterZero, htarget,
      hside, hmetricMixed, cutoff, hcutoff, hsupport, hcutoffSource, _hcoordinateSupport,
      hone, _hrange, inverse, hinverse, hinverseEq, measureBound, hmeasureBound,
      hdomination, localGraph, hgenerators, hdirichlet, _hgeneratorValues⟩ :=
    prepared_two_end_localized_H01_map seed data c b r₁ r₂ rate geometry R T hR hT largeR largeT hcompact p frontierPoint
  let coordinates := chart.chart.target ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let compact := closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  have hmap : MapsTo chart.chart.symm coordinates carrier := by
    intro point hp
    rw [← hclosure]
    apply (sphere_chart_closure_iff chart domain hside (chart.chart.map_target hp.1)).mpr
    simpa only [chart.chart.right_inv hp.1] using (show 0 ≤ point 0 from hp.2)
  have hcoordinateNeighborhood (point : SpatialPoint) (hp : point ∈ chart.chart.target) :
      coordinates ∈ 𝓝[closedUpperHalfSpace 0] point :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (chart.chart.open_target.mem_nhds hp)) self_mem_nhdsWithin
  have hmatrixC1 (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 1
        (chart.weightedPrincipal data withinCoefficient.tensor withinCoefficient.weight)
        (closedUpperHalfSpace 0) point := by
    have ht := htarget hp.1
    exact (chart.weightedPrincipal_contDiffWithinAt_of_inverse_mapsTo data
      (by norm_num : (1 : ℕ∞ω) ≤ ∞) carrier coordinates withinCoefficient.tensor
      withinCoefficient.weight ht hmap (hwithinTensorC1 _ (hmap ⟨ht, hp.2⟩))
      (hwithinWeightC1 _ (hmap ⟨ht, hp.2⟩))).mono_of_mem_nhdsWithin
        (hcoordinateNeighborhood point ht)
  have hmatrix : ContinuousOn
      (chart.weightedPrincipal data withinCoefficient.tensor withinCoefficient.weight) compact := by
    intro point hp
    exact (hmatrixC1 point hp).continuousWithinAt.mono inter_subset_right
  let matrixMap : CovariantTensor →L[ℝ] (SpatialPoint →L[ℝ] SpatialPoint) :=
    ⟨(Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap,
      (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional⟩
  have hmatrixAtZero : ContDiffWithinAt ℝ 1 (fun point =>
      Elliptic.matrixCLM (chart.weightedPrincipal data withinCoefficient.tensor withinCoefficient.weight point))
      (closedUpperHalfSpace 0) 0 :=
    matrixMap.contDiff.contDiffAt.comp_contDiffWithinAt (0 : SpatialPoint)
      (hmatrixC1 0 ⟨mem_closedBall_self houter.le, by simp [closedUpperHalfSpace]⟩)
  have hdriftC1 (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 1 (chart.weightedDrift data withinDrift) (closedUpperHalfSpace 0) point := by
    have ht := htarget hp.1
    exact (chart.weightedDrift_contDiffWithinAt_of_inverse_mapsTo data
      (by norm_num : (1 : ℕ∞ω) ≤ ∞) carrier coordinates withinDrift hmap ht
      (hwithinDrift _ (hmap ⟨ht, hp.2⟩))).mono_of_mem_nhdsWithin
        (hcoordinateNeighborhood point ht)
  have hdriftContinuous : ContinuousOn (chart.weightedDrift data withinDrift) compact := by
    intro point hp
    exact (hdriftC1 point hp).continuousWithinAt.mono inter_subset_right
  have hmatrixPositive (point : SpatialPoint) (hp : point ∈ compact) :
      (chart.weightedPrincipal data withinCoefficient.tensor withinCoefficient.weight point).PosDef :=
    chart.weightedPrincipal_posDef data withinCoefficient.tensor withinCoefficient.weight
      hsymmetric hpositive hweightPositive (htarget hp.1)
  have htrace (point : SpatialPoint) (hp : point ∈ ball (0 : SpatialPoint) outerRadius)
      (hz : point 0 = 0) : function (chart.chart.symm point) = 0 := by
    have ht := htarget (ball_subset_closedBall hp)
    apply hfunctionZero
    apply (sphere_chart_frontier_iff chart domain isOpen_interior hside (chart.chart.map_target ht)).mpr
    simpa only [chart.chart.right_inv ht] using hz
  have hmixed (row column : SpatialIndex) (hparity : ¬(row = 0 ↔ column = 0))
      (point : SpatialPoint) (hp : point ∈ ball (0 : SpatialPoint) outerRadius) (hz : point 0 = 0) :
      chart.weightedPrincipal data withinCoefficient.tensor withinCoefficient.weight point row column = 0 := by
    have ht := htarget (ball_subset_closedBall hp)
    have hh : point ∈ closedUpperHalfSpace (0 : SpatialIndex) := by
      change 0 ≤ point 0
      rw [hz]
    have hregion : chart.chart.symm ⁻¹' carrier ∈ 𝓝[closedUpperHalfSpace 0] point :=
      Filter.mem_of_superset (hcoordinateNeighborhood point ht) hmap
    rw [hwithinTensor, hwithinWeight]
    apply chart.within_principal_mixed_zero_of_trace data 0 0 outerRadius carrier
      prescribed function scale hscale ht hp hz hregion
      ((hfunction _ (hmap ⟨ht, hh⟩)).mdifferentiableWithinAt (by norm_num)) htrace
    · intro index hi
      exact ⟨hmetricMixed index 0 (by simp [hi]) point (ball_subset_closedBall hp) hz,
        hmetricMixed 0 index (by simp [hi]) point (ball_subset_closedBall hp) hz⟩
    · exact hparity
  have hinterior (point : M) (hp : point ∈ chart.chart.source) : (𝓡∂ 3).IsInteriorPoint point :=
    geometry.interior point
  have hinside (point : SpatialPoint) (hp : point ∈ openUpperHalfBall 0 (0 : SpatialPoint) outerRadius) :
      chart.chart.symm point ∈ domain := by
    have ht := htarget (ball_subset_closedBall hp.1)
    apply (hside _ (chart.chart.map_target ht)).mpr
    simpa only [chart.chart.right_inv ht] using (show 0 < point 0 from hp.2)
  have hdriftInterior (point : M) (hp : point ∈ domain) :
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
        (fun other => TotalSpace.mk' SpatialPoint other (withinDrift other)) point :=
    ((hwithinDrift point (interior_subset hp)).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hp)).of_le (by norm_num)
  obtain ⟨localRadius, hlocalRadius, hlocalSmall, coordinateValue, hcoordinateC1,
      hcoordinateValue, hzero, hholder⟩ :=
    exists_C1_coordinate_representative_of_bounded_upper_sphere_data data isOpen_interior hcompact
      chart hinterior withinCoefficient outerRadius houter htarget hinside cutoff hcutoff hsupport
      hcutoffSource hone localGraph hgenerators hdirichlet hmatrix hmatrixPositive hmatrixAtZero hmixed
      bulk hbulkContinuous sourceBound hsourceBound hbulkBound withinDrift hdriftInterior
      hdriftContinuous hdriftC1 boundaryLoad value hequationWithin
  have hlocalOuter : localRadius ≤ outerRadius := by linarith
  have hgraphValue := inner_graph_value_ae data hcompact chart outerRadius localRadius hlocalOuter htarget
    cutoff hcutoff hsupport hcutoffSource
    (fun point hp => hone point (closedBall_subset_closedBall hlocalSmall (ball_subset_closedBall hp)))
    localGraph hgenerators inverse hinverse hinverseEq measureBound hmeasureBound hdomination value
  let neighborhood := chart.representativeNeighborhood (ball (0 : SpatialPoint) localRadius)
  have hopen : IsOpen neighborhood := chart.isOpen_representativeNeighborhood isOpen_ball
  have hcenterNeighborhood : p ∈ neighborhood := by
    refine ⟨hcenterSource, ?_⟩
    change chart.chart (p) ∈ ball (0 : SpatialPoint) localRadius
    rw [hcenterZero]
    exact mem_ball_self hlocalRadius
  have hregionEq : chart.representativeNeighborhood
      (openUpperHalfBall 0 (0 : SpatialPoint) localRadius) = neighborhood ∩ domain := by
    ext point
    constructor
    · rintro ⟨hs, hb, hn⟩
      exact ⟨⟨hs, hb⟩, (hside point hs).mpr hn⟩
    · rintro ⟨⟨hs, hb⟩, hd⟩
      exact ⟨hs, hb, (hside point hs).mp hd⟩
  have hrepresentativeValue : coordinateValue ∘ chart.chart =ᵐ[data.volume.restrict
      (neighborhood ∩ domain)] (IntrinsicH1.valueMap data hcompact value : M → ℝ) := by
    rw [← hregionEq]
    exact chart.representative_ae_on_intrinsic_neighborhood data hinterior
      (isOpen_openUpperHalfBall 0 0 localRadius) (IntrinsicH1.valueMap data hcompact value)
      coordinateValue (hcoordinateValue.trans hgraphValue)
  refine ⟨chart,0,localRadius,hlocalRadius,hcenterNeighborhood,coordinateValue,
    hcoordinateC1,hrepresentativeValue,?_,hholder⟩
  intro point hin
  exact hzero (chart.chart point) hin.1.2
    ((sphere_chart_frontier_iff chart domain isOpen_interior hside hin.1.1).mp hin.2)
end
end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
