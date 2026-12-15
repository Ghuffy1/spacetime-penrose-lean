module

public import JSPPenrose.ContinuousRepresentativeGluing
public import Mathlib.Topology.Separation.Hausdorff

/-!
Local representatives on a domain with dense interior agree through its
boundary. The almost-everywhere identities are required only on the open
interior, while continuity determines the boundary values.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ContDiff Manifold

namespace JSPPenrose.ContinuousRepresentativeGluing

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
  {measure : Measure X} [Measure.IsOpenPosMeasure measure]

theorem eqOn_relative_overlap_of_interior_ae
    (domain : Set X) (hregular : domain ⊆ closure (interior domain))
    {first second : Set X} (hfirst : IsOpen first) (hsecond : IsOpen second)
    (function firstRepresentative secondRepresentative : X → ℝ)
    (hfirstContinuous : ContinuousOn firstRepresentative (first ∩ domain))
    (hsecondContinuous : ContinuousOn secondRepresentative (second ∩ domain))
    (hfirstEqual : firstRepresentative =ᵐ[measure.restrict (first ∩ interior domain)] function)
    (hsecondEqual : secondRepresentative =ᵐ[measure.restrict (second ∩ interior domain)] function) :
    EqOn firstRepresentative secondRepresentative ((first ∩ second) ∩ domain) := by
  let overlap := (first ∩ second) ∩ interior domain
  have hoverlapFirst : overlap ⊆ first ∩ interior domain := fun _ hpoint => ⟨hpoint.1.1, hpoint.2⟩
  have hoverlapSecond : overlap ⊆ second ∩ interior domain := fun _ hpoint => ⟨hpoint.1.2, hpoint.2⟩
  have hfirstDomain : overlap ⊆ first ∩ domain := fun _ hpoint =>
    ⟨hpoint.1.1, interior_subset hpoint.2⟩
  have hsecondDomain : overlap ⊆ second ∩ domain := fun _ hpoint =>
    ⟨hpoint.1.2, interior_subset hpoint.2⟩
  have hfirstAE : firstRepresentative =ᵐ[measure.restrict overlap] function :=
    ae_restrict_of_ae_restrict_of_subset hoverlapFirst hfirstEqual
  have hsecondAE : secondRepresentative =ᵐ[measure.restrict overlap] function :=
    ae_restrict_of_ae_restrict_of_subset hoverlapSecond hsecondEqual
  have hequal : EqOn firstRepresentative secondRepresentative overlap :=
    Measure.eqOn_open_of_ae_eq
      (Filter.EventuallyEq.trans hfirstAE (Filter.EventuallyEq.symm hsecondAE))
      ((hfirst.inter hsecond).inter isOpen_interior)
      (hfirstContinuous.mono hfirstDomain) (hsecondContinuous.mono hsecondDomain)
  have hrelativeFirst : ((first ∩ second) ∩ domain) ⊆ first ∩ domain :=
    fun _ hpoint => ⟨hpoint.1.1, hpoint.2⟩
  have hrelativeSecond : ((first ∩ second) ∩ domain) ⊆ second ∩ domain :=
    fun _ hpoint => ⟨hpoint.1.2, hpoint.2⟩
  apply hequal.of_subset_closure
    (hfirstContinuous.mono hrelativeFirst)
    (hsecondContinuous.mono hrelativeSecond)
  · exact fun _ hpoint => ⟨hpoint.1, interior_subset hpoint.2⟩
  · intro point hpoint
    exact (hfirst.inter hsecond).inter_closure ⟨hpoint.1, hregular hpoint.2⟩

theorem exists_relative_continuous_representative
    (domain : Set X) (hregular : domain ⊆ closure (interior domain))
    (function : X → ℝ)
    (hlocal : ∀ point ∈ domain, ∃ neighborhood : Set X, IsOpen neighborhood ∧
      point ∈ neighborhood ∧ ∃ representative : X → ℝ,
        ContinuousOn representative (neighborhood ∩ domain) ∧
        representative =ᵐ[measure.restrict (neighborhood ∩ interior domain)] function) :
    ∃ representative : X → ℝ, ContinuousOn representative domain ∧
      representative =ᵐ[measure.restrict (interior domain)] function ∧
      ∀ neighborhood : Set X, IsOpen neighborhood →
        ∀ localRepresentative : X → ℝ, ContinuousOn localRepresentative (neighborhood ∩ domain) →
          localRepresentative =ᵐ[measure.restrict (neighborhood ∩ interior domain)] function →
            EqOn representative localRepresentative (neighborhood ∩ domain) := by
  classical
  have hsubtype (point : domain) := hlocal point.val point.property
  choose neighborhood hopen hpoint localRepresentative hcontinuous hequal using hsubtype
  have hcompatible (first second : domain) :
      EqOn (localRepresentative first) (localRepresentative second)
        ((neighborhood first ∩ neighborhood second) ∩ domain) :=
    eqOn_relative_overlap_of_interior_ae domain hregular (hopen first) (hopen second)
      function (localRepresentative first) (localRepresentative second)
      (hcontinuous first) (hcontinuous second) (hequal first) (hequal second)
  let representative : X → ℝ := fun point =>
    if hmember : point ∈ domain then localRepresentative ⟨point, hmember⟩ point else 0
  have hlocalEq (center : domain) :
      EqOn representative (localRepresentative center) (neighborhood center ∩ domain) := by
    intro point hmember
    change (if h : point ∈ domain then localRepresentative ⟨point, h⟩ point else 0) = _
    rw [dif_pos hmember.2]
    exact hcompatible ⟨point, hmember.2⟩ center
      ⟨⟨hpoint ⟨point, hmember.2⟩, hmember.1⟩, hmember.2⟩
  have hresultContinuous : ContinuousOn representative domain := by
    intro point hdomain
    have hneighborhood : neighborhood ⟨point, hdomain⟩ ∩ domain ∈ 𝓝[domain] point :=
      inter_mem (mem_nhdsWithin_of_mem_nhds
        ((hopen ⟨point, hdomain⟩).mem_nhds (hpoint ⟨point, hdomain⟩))) self_mem_nhdsWithin
    have hlocalContinuous : ContinuousWithinAt (localRepresentative ⟨point, hdomain⟩) domain point :=
      (hcontinuous ⟨point, hdomain⟩ point ⟨hpoint ⟨point, hdomain⟩, hdomain⟩).mono_of_mem_nhdsWithin
        hneighborhood
    exact hlocalContinuous.congr_of_eventuallyEq_of_mem
      (Filter.mem_of_superset hneighborhood (hlocalEq ⟨point, hdomain⟩)) hdomain
  have hlocalAE (center : domain) :
      representative =ᵐ[measure.restrict (neighborhood center ∩ interior domain)] function := by
    have hlocalEqInterior : EqOn representative (localRepresentative center)
        (neighborhood center ∩ interior domain) := fun _ hmember =>
      hlocalEq center ⟨hmember.1, interior_subset hmember.2⟩
    have hlocalRepresentative : representative =ᵐ[
        measure.restrict (neighborhood center ∩ interior domain)] localRepresentative center :=
      (ae_restrict_mem ((hopen center).inter isOpen_interior).measurableSet).mono hlocalEqInterior
    exact Filter.EventuallyEq.trans hlocalRepresentative (hequal center)
  obtain ⟨cover, hcountable, hcover⟩ :=
    isOpen_iUnion_countable (fun center => neighborhood center ∩ interior domain)
      (fun center => (hopen center).inter isOpen_interior)
  have hall : (⋃ center : domain, neighborhood center ∩ interior domain) = interior domain := by
    apply Subset.antisymm
    · exact iUnion_subset (fun _ => inter_subset_right)
    · intro point hdomain
      exact mem_iUnion.mpr ⟨⟨point, interior_subset hdomain⟩,
        hpoint ⟨point, interior_subset hdomain⟩, hdomain⟩
  have hcovered : (⋃ center ∈ cover, neighborhood center ∩ interior domain) = interior domain :=
    hcover.trans hall
  have hresultAE : representative =ᵐ[measure.restrict (interior domain)] function := by
    rw [← hcovered]
    exact (ae_eq_restrict_biUnion_iff (fun center => neighborhood center ∩ interior domain)
      hcountable representative function).mpr (fun center _ => hlocalAE center)
  refine ⟨representative, hresultContinuous, hresultAE, ?_⟩
  intro other hother otherRepresentative hotherContinuous hotherAE
  have hequal := eqOn_relative_overlap_of_interior_ae domain hregular isOpen_univ hother
    function representative otherRepresentative
    (hresultContinuous.mono inter_subset_right) hotherContinuous
    (by simpa only [univ_inter] using hresultAE) hotherAE
  simpa only [univ_inter] using hequal

end JSPPenrose.ContinuousRepresentativeGluing

namespace JSPPenrose.ManifoldMixedGraph

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance relativeRepresentativeMeasurableSpace : MeasurableSpace M := borel M
local instance relativeRepresentativeBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_relative_intrinsic_representative
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (domain : Set M) (hregular : domain ⊆ closure (interior domain))
    (function : M → ℝ) (order : ℕ∞ω)
    (hlocal : ∀ point ∈ domain, ∃ neighborhood : Set M, IsOpen neighborhood ∧
      point ∈ neighborhood ∧ ∃ representative : M → ℝ,
        ContinuousOn representative (neighborhood ∩ domain) ∧
        representative =ᵐ[data.volume.restrict (neighborhood ∩ interior domain)] function ∧
        ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) order representative domain point) :
    ∃ representative : M → ℝ, ContinuousOn representative domain ∧
      representative =ᵐ[data.volume.restrict (interior domain)] function ∧
      (∀ point ∈ domain, ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) order representative domain point) ∧
      ∀ neighborhood : Set M, IsOpen neighborhood →
        ∀ localRepresentative : M → ℝ, ContinuousOn localRepresentative (neighborhood ∩ domain) →
          localRepresentative =ᵐ[data.volume.restrict (neighborhood ∩ interior domain)] function →
            EqOn representative localRepresentative (neighborhood ∩ domain) := by
  letI : SecondCountableTopology M := endChart.secondCountableTopology
  letI : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  obtain ⟨representative, hcontinuous, hequal, hunique⟩ :=
    ContinuousRepresentativeGluing.exists_relative_continuous_representative
      domain hregular function (fun point hpoint => by
        obtain ⟨neighborhood, hopen, hmember, localRepresentative, hlocalContinuous, hlocalEqual, _⟩ :=
          hlocal point hpoint
        exact ⟨neighborhood, hopen, hmember, localRepresentative, hlocalContinuous, hlocalEqual⟩)
  refine ⟨representative, hcontinuous, hequal, ?_, hunique⟩
  intro point hpoint
  obtain ⟨neighborhood, hopen, hmember, localRepresentative, hlocalContinuous, hlocalEqual, hsmooth⟩ :=
    hlocal point hpoint
  have hlocalEq := hunique neighborhood hopen localRepresentative hlocalContinuous hlocalEqual
  have hneighborhood : neighborhood ∩ domain ∈ 𝓝[domain] point :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hmember)) self_mem_nhdsWithin
  exact hsmooth.congr_of_eventuallyEq_of_mem
    (Filter.mem_of_superset hneighborhood hlocalEq) hpoint

end JSPPenrose.ManifoldMixedGraph
