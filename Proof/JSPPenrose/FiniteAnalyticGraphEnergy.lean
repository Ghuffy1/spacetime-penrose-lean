module

public import JSPPenrose.InteriorGraphEnergyEquivalence
public import JSPPenrose.AnalyticGeneratorGraph
public import JSPPenrose.BoundaryGeneratorEnergyEquivalence
public import JSPPenrose.ActualAnalyticL2Compactness

/-!
Finite smooth localization turns the actual coordinate graph estimates
into two-sided intrinsic H1 energy estimates. Constants are fixed before
the smooth generator. The local estimates are supplied by the interior
and boundary energy constructions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal
open EllipticPdes.Sobolev

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
  {data : SmoothInitialData M} {domain compact : Set M}
  {index : Type*} [Fintype index]

local instance finiteAnalyticEnergyMeasurableSpace : MeasurableSpace M := borel M
local instance finiteAnalyticEnergyBorelSpace : BorelSpace M := ⟨rfl⟩

theorem analyticGeneratorGraph_norm_sq_eq_sum
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (patch : index → ScalarAnalyticPatchLabel data)
    (hsubordinate : ∀ i, tsupport (partition i) ⊆ (patch i).coordinates.domain)
    (hcompact : ∀ i, HasCompactSupport (partition i))
    (function : smoothGenerators domain) :
    ‖analyticGeneratorGraph partition patch hsubordinate hcompact function‖ ^ 2 =
      ∑ i, ‖analyticGeneratorComponent (patch i) (partition i) (partition i).contMDiff
        (hcompact i) (hsubordinate i) function‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  rfl

theorem finite_analytic_graph_energy_equivalence
    (partition : SmoothPartitionOfUnity index (𝓡∂ 3) M compact)
    (patch : index → ScalarAnalyticPatchLabel data)
    (hsubordinate : ∀ i, tsupport (partition i) ⊆ (patch i).coordinates.domain)
    (hcompact : ∀ i, HasCompactSupport (partition i))
    (hdomain : domain ⊆ compact) (hdomainCompact : IsCompact (closure domain))
    (hlocal : ∀ i, ∃ forward reverse : ℝ, 0 ≤ forward ∧ 0 ≤ reverse ∧
      ∀ function : smoothGenerators domain,
        ‖analyticGeneratorComponent (patch i) (partition i) (partition i).contMDiff
          (hcompact i) (hsubordinate i) function‖ ^ 2 ≤
            forward * data.scalarH1Energy (function : M → ℝ) ∧
        data.scalarH1Energy (localizedGenerator partition i function) ≤
          reverse * ‖analyticGeneratorComponent (patch i) (partition i) (partition i).contMDiff
            (hcompact i) (hsubordinate i) function‖ ^ 2) :
    ∃ forward reverse : ℝ, 0 ≤ forward ∧ 0 ≤ reverse ∧
      ∀ function : smoothGenerators domain,
        ‖analyticGeneratorGraph partition patch hsubordinate hcompact function‖ ^ 2 ≤
          forward * data.scalarH1Energy (function : M → ℝ) ∧
        data.scalarH1Energy (function : M → ℝ) ≤
          reverse * ‖analyticGeneratorGraph partition patch hsubordinate hcompact function‖ ^ 2 := by
  classical
  choose forward reverse hforward hreverse hlocalBound using hlocal
  let forwardConstant := ∑ i, forward i
  let reverseConstant := (Fintype.card index : ℝ) * ∑ i, reverse i
  refine ⟨forwardConstant, reverseConstant,
    Finset.sum_nonneg (fun i _ => hforward i),
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun i _ => hreverse i)), ?_⟩
  intro function
  constructor
  · rw [analyticGeneratorGraph_norm_sq_eq_sum]
    calc
      _ ≤ ∑ i, forward i * data.scalarH1Energy (function : M → ℝ) :=
        Finset.sum_le_sum (fun i _ => (hlocalBound i function).1)
      _ = forwardConstant * data.scalarH1Energy (function : M → ℝ) :=
        (Finset.sum_mul ..).symm
  · have hreverseLe (i : index) : reverse i ≤ ∑ j, reverse j :=
      Finset.single_le_sum (fun j _ => hreverse j) (Finset.mem_univ i)
    have hlocalSum : (∑ i, data.scalarH1Energy (localizedGenerator partition i function)) ≤
        (∑ i, reverse i) * ‖analyticGeneratorGraph partition patch hsubordinate hcompact function‖ ^ 2 := by
      rw [analyticGeneratorGraph_norm_sq_eq_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      exact (hlocalBound i function).2.trans
        (mul_le_mul_of_nonneg_right (hreverseLe i) (sq_nonneg _))
    calc
      data.scalarH1Energy (function : M → ℝ) ≤ (Fintype.card index : ℝ) *
          ∑ i, data.scalarH1Energy (localizedGenerator partition i function) :=
        integrated_localization_energy_lower_bound data partition hdomain hdomainCompact function
      _ ≤ (Fintype.card index : ℝ) * ((∑ i, reverse i) *
          ‖analyticGeneratorGraph partition patch hsubordinate hcompact function‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hlocalSum (Nat.cast_nonneg _)
      _ = reverseConstant * ‖analyticGeneratorGraph partition patch hsubordinate hcompact function‖ ^ 2 :=
        (mul_assoc _ _ _).symm

theorem exists_centered_analytic_graph_energy_neighborhood
    (data : SmoothInitialData M) (point : M) :
    ∃ patch : ScalarAnalyticPatchLabel data, patch.coordinates.center = point ∧
      ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧
        ∃ hsubset : neighborhood ⊆ patch.coordinates.domain,
          ∀ (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
            (hcompact : HasCompactSupport cutoff) (hsubordinate : tsupport cutoff ⊆ neighborhood),
            ∃ forward reverse : ℝ, 0 ≤ forward ∧ 0 ≤ reverse ∧
              ∀ (domain : Set M), IsCompact (closure domain) →
                ∀ function : smoothGenerators domain,
                  ‖analyticGeneratorComponent patch cutoff hcutoff hcompact
                    (hsubordinate.trans hsubset) function‖ ^ 2 ≤
                      forward * data.scalarH1Energy (function : M → ℝ) ∧
                  data.scalarH1Energy (localizedScalar cutoff function) ≤
                    reverse * ‖analyticGeneratorComponent patch cutoff hcutoff hcompact
                      (hsubordinate.trans hsubset) function‖ ^ 2 := by
  obtain ⟨patch, hcenter⟩ := ScalarAnalyticPatchLabel.exists_centered data point
  cases patch with
  | inl interiorPatch =>
      change interiorPatch.center = point at hcenter
      obtain ⟨region, hopen, hmem, hsource, henergy⟩ :=
        exists_interior_generator_graph_energy_equivalence_neighborhood data
          interiorPatch.center interiorPatch.isInterior
      let neighborhood := region ∩ interiorPatch.coordinates.domain
      have hsubset : neighborhood ⊆ interiorPatch.coordinates.domain := inter_subset_right
      refine ⟨Sum.inl interiorPatch, hcenter, neighborhood,
        hopen.inter interiorPatch.coordinates.domain_open, ?_, hsubset, ?_⟩
      · change point ∈ region ∩ interiorPatch.coordinates.domain
        rw [← hcenter]
        exact ⟨hmem, interiorPatch.coordinates.center_mem_domain⟩
      · intro cutoff hcutoff hcompact hsubordinate
        obtain ⟨forward, reverse, hforward, hreverse, hbound⟩ :=
          henergy cutoff hcutoff hcompact (hsubordinate.trans inter_subset_left)
        obtain ⟨localConstant, hlocalConstant, hlocalBound⟩ :=
          exists_localized_scalar_energy_bound data cutoff hcutoff hcompact
        refine ⟨forward * localConstant, reverse, mul_nonneg hforward hlocalConstant, hreverse, ?_⟩
        intro domain hdomain function
        refine ⟨?_, (hbound domain function).2⟩
        exact (hbound domain function).1.trans
          ((mul_le_mul_of_nonneg_left (hlocalBound domain hdomain function) hforward).trans_eq
            (mul_assoc _ _ _).symm)
  | inr boundaryPatch =>
      change boundaryPatch.center.val = point at hcenter
      obtain ⟨smaller, hsmallCenter, _hchange, _hcoordinate, _hparametrization,
        neighborhood, hopen, hmem, hsubset, henergy⟩ :=
          boundaryPatch.exists_local_boundary_generator_energy_equivalence
      refine ⟨Sum.inr smaller, ?_, neighborhood, hopen, ?_, hsubset, ?_⟩
      · change smaller.center.val = point
        rw [hsmallCenter, hcenter]
      · simpa only [hsmallCenter, hcenter] using hmem
      · intro cutoff hcutoff hcompact hsubordinate
        exact henergy cutoff hcutoff hcompact hsubordinate

theorem exists_actual_finite_analytic_graph_energy_equivalence
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (compact : Set M) (hcompactSet : IsCompact compact) :
    ∃ (indices : Finset M) (patch : indices → ScalarAnalyticPatchLabel data),
      ∃ partition : SmoothPartitionOfUnity indices (𝓡∂ 3) M compact,
        ∃ hsubordinate : ∀ i, tsupport (partition i) ⊆ (patch i).coordinates.domain,
          ∃ hcompactSupport : ∀ i, HasCompactSupport (partition i),
            ∃ forward reverse : ℝ, 0 ≤ forward ∧ 0 ≤ reverse ∧
              ∀ (domain : Set M), domain ⊆ compact → IsCompact (closure domain) →
                ∀ function : smoothGenerators domain,
                  ‖analyticGeneratorGraph partition patch hsubordinate hcompactSupport function‖ ^ 2 ≤
                    forward * data.scalarH1Energy (function : M → ℝ) ∧
                  data.scalarH1Energy (function : M → ℝ) ≤
                    reverse * ‖analyticGeneratorGraph partition patch hsubordinate hcompactSupport function‖ ^ 2 := by
  letI : SigmaCompactSpace M := endChart.sigmaCompactSpace
  classical
  choose patch _hcenter neighborhood hopen hpoint hsubset henergy using
    exists_centered_analytic_graph_energy_neighborhood data
  have hcover : compact ⊆ ⋃ point : M, neighborhood point := by
    intro point _
    exact mem_iUnion.mpr ⟨point, hpoint point⟩
  obtain ⟨indices, hindices⟩ := hcompactSet.elim_finite_subcover neighborhood hopen hcover
  let selectedPatch (i : indices) := patch i.val
  let selectedNeighborhood (i : indices) := neighborhood i.val
  have hselectedCover : compact ⊆ ⋃ i : indices, selectedNeighborhood i := by
    intro point hpointCompact
    obtain ⟨center, hcenterIndex, hcovered⟩ := mem_iUnion₂.mp (hindices hpointCompact)
    exact mem_iUnion.mpr ⟨⟨center, hcenterIndex⟩, hcovered⟩
  obtain ⟨partition, hsupport⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓡∂ 3) hcompactSet.isClosed selectedNeighborhood (fun i => hopen i.val) hselectedCover
  let hsubordinate (i : indices) : tsupport (partition i) ⊆ (selectedPatch i).coordinates.domain :=
    (hsupport i).trans (hsubset i.val)
  have hcompactSupport (i : indices) : HasCompactSupport (partition i) :=
    (selectedPatch i).isCompact_closure_domain.of_isClosed_subset (isClosed_tsupport _)
      ((hsubordinate i).trans subset_closure)
  choose forward reverse hforward hreverse hbound using fun i : indices =>
    henergy i.val (partition i) (partition i).contMDiff (hcompactSupport i) (hsupport i)
  let forwardConstant := ∑ i, forward i
  let reverseConstant := (Fintype.card indices : ℝ) * ∑ i, reverse i
  refine ⟨indices, selectedPatch, partition, hsubordinate, hcompactSupport,
    forwardConstant, reverseConstant, Finset.sum_nonneg (fun i _ => hforward i),
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun i _ => hreverse i)), ?_⟩
  intro domain hdomain hdomainCompact function
  have hlocal (i : indices) := hbound i domain hdomainCompact function
  constructor
  · rw [analyticGeneratorGraph_norm_sq_eq_sum]
    calc
      _ ≤ ∑ i, forward i * data.scalarH1Energy (function : M → ℝ) :=
        Finset.sum_le_sum (fun i _ => (hlocal i).1)
      _ = forwardConstant * data.scalarH1Energy (function : M → ℝ) := (Finset.sum_mul ..).symm
  · have hreverseLe (i : indices) : reverse i ≤ ∑ j, reverse j :=
      Finset.single_le_sum (fun j _ => hreverse j) (Finset.mem_univ i)
    have hlocalSum : (∑ i, data.scalarH1Energy (localizedGenerator partition i function)) ≤
        (∑ i, reverse i) *
          ‖analyticGeneratorGraph partition selectedPatch hsubordinate hcompactSupport function‖ ^ 2 := by
      rw [analyticGeneratorGraph_norm_sq_eq_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      exact (hlocal i).2.trans
        (mul_le_mul_of_nonneg_right (hreverseLe i) (sq_nonneg _))
    calc
      data.scalarH1Energy (function : M → ℝ) ≤ (Fintype.card indices : ℝ) *
          ∑ i, data.scalarH1Energy (localizedGenerator partition i function) :=
        integrated_localization_energy_lower_bound data partition hdomain hdomainCompact function
      _ ≤ (Fintype.card indices : ℝ) * ((∑ i, reverse i) *
          ‖analyticGeneratorGraph partition selectedPatch hsubordinate hcompactSupport function‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hlocalSum (Nat.cast_nonneg _)
      _ = reverseConstant *
          ‖analyticGeneratorGraph partition selectedPatch hsubordinate hcompactSupport function‖ ^ 2 :=
        (mul_assoc _ _ _).symm

theorem exists_actual_finite_energy_graph_and_compact_value
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (compact : Set M) (hcompactSet : IsCompact compact) :
    ∃ (indices : Finset M) (patch : indices → ScalarAnalyticPatchLabel data),
      ∃ partition : SmoothPartitionOfUnity indices (𝓡∂ 3) M compact,
        ∃ neighborhood : indices → Set M,
          ∃ hopen : ∀ i, IsOpen (neighborhood i),
            ∃ hsubset : ∀ i, neighborhood i ⊆ (patch i).coordinates.domain,
              ∃ hsupport : ∀ i, tsupport (partition i) ⊆ neighborhood i,
                ∃ hcompactSupport : ∀ i, HasCompactSupport (partition i),
                  ∃ coordinate : indices → M → SpatialPoint,
                    ∃ hcoordinate : ∀ i, Measurable (coordinate i),
                      ∃ hequal : ∀ i point, point ∈ neighborhood i →
                        coordinate i point = (patch i).coordinates.coordinate point,
                        ∃ measureBound : indices → ℝ≥0∞,
                          ∃ hmeasureBound : ∀ i, measureBound i ≠ ⊤,
                            ∃ hdomination : ∀ i,
                              Measure.map (coordinate i) (data.volume.restrict (neighborhood i)) ≤
                                measureBound i • (volume : Measure SpatialPoint),
                              ∃ forward reverse : ℝ, 0 ≤ forward ∧ 0 ≤ reverse ∧
                                (∀ (domain : Set M), domain ⊆ compact → IsCompact (closure domain) →
                                  ∀ function : smoothGenerators domain,
                                    ‖analyticGeneratorGraph partition patch
                                      (fun i => (hsupport i).trans (hsubset i)) hcompactSupport function‖ ^ 2 ≤
                                        forward * data.scalarH1Energy (function : M → ℝ) ∧
                                    data.scalarH1Energy (function : M → ℝ) ≤
                                      reverse * ‖analyticGeneratorGraph partition patch
                                        (fun i => (hsupport i).trans (hsubset i)) hcompactSupport function‖ ^ 2) ∧
                                (∀ domain : Set M,
                                  IsCompactOperator (analyticCompletedValue partition patch neighborhood
                                    (fun i => (hopen i).measurableSet) hsubset hsupport hcompactSupport
                                    coordinate hcoordinate measureBound hmeasureBound hdomination
                                    (domain := domain))) ∧
                                ∀ (domain : Set M), domain ⊆ compact →
                                  ∀ function : smoothGenerators domain,
                                    (analyticAmbientValue data.volume neighborhood
                                      (fun i => (hopen i).measurableSet) coordinate hcoordinate measureBound
                                      hmeasureBound hdomination (analyticGeneratorGraph partition patch
                                        (fun i => (hsupport i).trans (hsubset i)) hcompactSupport function) : M → ℝ)
                                      =ᵐ[data.volume] (function : M → ℝ) := by
  letI : SigmaCompactSpace M := endChart.sigmaCompactSpace
  classical
  have hchoice (point : M) :
      ∃ patch : ScalarAnalyticPatchLabel data,
        ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧
          ∃ hsubset : neighborhood ⊆ patch.coordinates.domain,
            ∃ coordinate : M → SpatialPoint, Measurable coordinate ∧
              (∀ other ∈ neighborhood, coordinate other = patch.coordinates.coordinate other) ∧
              ∃ measureBound : ℝ≥0∞, measureBound ≠ ⊤ ∧
                Measure.map coordinate (data.volume.restrict neighborhood) ≤
                  measureBound • (volume : Measure SpatialPoint) ∧
                ∀ (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
                  (hcompact : HasCompactSupport cutoff) (hsubordinate : tsupport cutoff ⊆ neighborhood),
                  ∃ forward reverse : ℝ, 0 ≤ forward ∧ 0 ≤ reverse ∧
                    ∀ (domain : Set M), IsCompact (closure domain) →
                      ∀ function : smoothGenerators domain,
                        ‖analyticGeneratorComponent patch cutoff hcutoff hcompact
                          (hsubordinate.trans hsubset) function‖ ^ 2 ≤
                            forward * data.scalarH1Energy (function : M → ℝ) ∧
                        data.scalarH1Energy (localizedScalar cutoff function) ≤
                          reverse * ‖analyticGeneratorComponent patch cutoff hcutoff hcompact
                            (hsubordinate.trans hsubset) function‖ ^ 2 := by
    obtain ⟨patch, hcenter, energyRegion, henergyOpen, henergyPoint, henergySubset, henergy⟩ :=
      exists_centered_analytic_graph_energy_neighborhood data point
    have htarget : MeasurableSet patch.coordinates.target := by
      cases patch with
      | inl interiorPatch => exact isClosed_closedBall.measurableSet
      | inr boundaryPatch => exact (isClosed_closedBall.inter (𝓡∂ 3).isClosed_range).measurableSet
    have hmeasureChoice : ∃ region : Set M, IsOpen region ∧ point ∈ region ∧
        region ⊆ patch.coordinates.domain ∧
        ∃ forward reverse : ℝ≥0∞, forward ≠ ⊤ ∧ reverse ≠ ⊤ ∧
          ∀ selected ⊆ region,
            volume (patch.coordinates.coordinate '' selected) ≤ forward * data.volume selected ∧
            data.volume selected ≤ reverse * volume (patch.coordinates.coordinate '' selected) := by
      cases patch with
      | inl interiorPatch =>
          change interiorPatch.center = point at hcenter
          obtain ⟨forward, _hforward, reverse, _hreverse, region, hregion, _hsource, hcomparison⟩ :=
            data.local_volume_comparison interiorPatch.center
          let measureRegion := interior region ∩ interiorPatch.coordinates.domain
          refine ⟨measureRegion, isOpen_interior.inter interiorPatch.coordinates.domain_open, ?_,
            inter_subset_right, (forward : ℝ≥0∞) ^ (3 : ℝ), (reverse : ℝ≥0∞) ^ (3 : ℝ),
            by finiteness, by finiteness, ?_⟩
          · have hpointEq : interiorPatch.center = point := hcenter
            subst point
            exact ⟨mem_interior_iff_mem_nhds.mpr hregion,
              interiorPatch.coordinates.center_mem_domain⟩
          · intro selected hselected
            exact hcomparison selected ((hselected.trans inter_subset_left).trans interior_subset)
      | inr boundaryPatch =>
          change boundaryPatch.center.val = point at hcenter
          obtain ⟨region, hopen, hpointRegion, hsubset, forward, reverse,
              hforward, hreverse, hcomparison⟩ := boundaryPatch.exists_local_volume_comparison
          exact ⟨region, hopen, by simpa only [hcenter] using hpointRegion, hsubset,
            forward, reverse, hforward, hreverse, hcomparison⟩
    obtain ⟨measureRegion, hmeasureOpen, hmeasurePoint, _hmeasureSubset, forwardMeasure, reverseMeasure,
      hforwardMeasure, hreverseMeasure, hcomparison⟩ := hmeasureChoice
    let neighborhood := energyRegion ∩ measureRegion
    have hopen : IsOpen neighborhood := henergyOpen.inter hmeasureOpen
    have hsubset : neighborhood ⊆ patch.coordinates.domain := inter_subset_left.trans henergySubset
    obtain ⟨coordinate, _parametrization, hcoordinate, _hparametrization, hequal,
      _hinverseEqual, hdomination, _hinverseDomination⟩ :=
      patch.coordinates.exists_restricted_measure_dominations data htarget neighborhood hopen hsubset
        forwardMeasure reverseMeasure hforwardMeasure hreverseMeasure
        (fun selected hselected => hcomparison selected (hselected.trans inter_subset_right))
    refine ⟨patch, neighborhood, hopen, ⟨henergyPoint, hmeasurePoint⟩, hsubset,
      coordinate, hcoordinate, hequal, reverseMeasure, hreverseMeasure,
      hdomination.trans (by gcongr; exact Measure.restrict_le_self), ?_⟩
    intro cutoff hcutoff hcompact hsubordinate
    exact henergy cutoff hcutoff hcompact (hsubordinate.trans inter_subset_left)
  choose patch neighborhood hopen hpoint hsubset coordinate hcoordinate hequal
    measureBound hmeasureBound hdomination henergy using hchoice
  have hcover : compact ⊆ ⋃ point : M, neighborhood point := by
    intro point _
    exact mem_iUnion.mpr ⟨point, hpoint point⟩
  obtain ⟨indices, hindices⟩ := hcompactSet.elim_finite_subcover neighborhood hopen hcover
  let selectedPatch (i : indices) := patch i.val
  let selectedNeighborhood (i : indices) := neighborhood i.val
  have hselectedCover : compact ⊆ ⋃ i : indices, selectedNeighborhood i := by
    intro point hpointCompact
    obtain ⟨center, hcenterIndex, hcovered⟩ := mem_iUnion₂.mp (hindices hpointCompact)
    exact mem_iUnion.mpr ⟨⟨center, hcenterIndex⟩, hcovered⟩
  obtain ⟨partition, hsupport⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓡∂ 3) hcompactSet.isClosed selectedNeighborhood (fun i => hopen i.val) hselectedCover
  have hcompactSupport (i : indices) : HasCompactSupport (partition i) :=
    (selectedPatch i).isCompact_closure_domain.of_isClosed_subset (isClosed_tsupport _)
      (((hsupport i).trans (hsubset i.val)).trans subset_closure)
  choose forward reverse hforward hreverse hbound using fun i : indices =>
    henergy i.val (partition i) (partition i).contMDiff (hcompactSupport i) (hsupport i)
  let forwardConstant := ∑ i, forward i
  let reverseConstant := (Fintype.card indices : ℝ) * ∑ i, reverse i
  refine ⟨indices, selectedPatch, partition, selectedNeighborhood, (fun i => hopen i.val),
    (fun i => hsubset i.val), hsupport, hcompactSupport, (fun i => coordinate i.val),
    (fun i => hcoordinate i.val), (fun i => hequal i.val), (fun i => measureBound i.val),
    (fun i => hmeasureBound i.val), (fun i => hdomination i.val), forwardConstant, reverseConstant,
    Finset.sum_nonneg (fun i _ => hforward i),
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun i _ => hreverse i)), ?_, ?_, ?_⟩
  · intro domain hdomain hdomainCompact function
    have hlocal (i : indices) := hbound i domain hdomainCompact function
    constructor
    · rw [analyticGeneratorGraph_norm_sq_eq_sum]
      calc
        _ ≤ ∑ i, forward i * data.scalarH1Energy (function : M → ℝ) :=
          Finset.sum_le_sum (fun i _ => (hlocal i).1)
        _ = forwardConstant * data.scalarH1Energy (function : M → ℝ) := (Finset.sum_mul ..).symm
    · have hreverseLe (i : indices) : reverse i ≤ ∑ j, reverse j :=
        Finset.single_le_sum (fun j _ => hreverse j) (Finset.mem_univ i)
      have hlocalSum : (∑ i, data.scalarH1Energy (localizedGenerator partition i function)) ≤
          (∑ i, reverse i) * ‖analyticGeneratorGraph partition selectedPatch
            (fun i => (hsupport i).trans (hsubset i.val)) hcompactSupport function‖ ^ 2 := by
        rw [analyticGeneratorGraph_norm_sq_eq_sum, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        exact (hlocal i).2.trans (mul_le_mul_of_nonneg_right (hreverseLe i) (sq_nonneg _))
      calc
        data.scalarH1Energy (function : M → ℝ) ≤ (Fintype.card indices : ℝ) *
            ∑ i, data.scalarH1Energy (localizedGenerator partition i function) :=
          integrated_localization_energy_lower_bound data partition hdomain hdomainCompact function
        _ ≤ (Fintype.card indices : ℝ) * ((∑ i, reverse i) *
            ‖analyticGeneratorGraph partition selectedPatch
              (fun i => (hsupport i).trans (hsubset i.val)) hcompactSupport function‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hlocalSum (Nat.cast_nonneg _)
        _ = reverseConstant * ‖analyticGeneratorGraph partition selectedPatch
            (fun i => (hsupport i).trans (hsubset i.val)) hcompactSupport function‖ ^ 2 :=
          (mul_assoc _ _ _).symm
  · intro domain
    exact analyticCompletedValue_isCompact partition selectedPatch selectedNeighborhood
      (fun i => (hopen i.val).measurableSet) (fun i => hsubset i.val) hsupport hcompactSupport
      (fun i => coordinate i.val) (fun i => hcoordinate i.val) (fun i => measureBound i.val)
      (fun i => hmeasureBound i.val) (fun i => hdomination i.val)
  · intro domain hdomain function
    exact analyticAmbientValue_on_generator partition selectedPatch selectedNeighborhood
      (fun i => (hopen i.val).measurableSet) (fun i => hsubset i.val) hsupport hcompactSupport
      (fun i => coordinate i.val) (fun i => hcoordinate i.val) (fun i => hequal i.val)
      (fun i => measureBound i.val) (fun i => hmeasureBound i.val) (fun i => hdomination i.val)
      hdomain function

end

end JSPPenrose.ManifoldMixedGraph
