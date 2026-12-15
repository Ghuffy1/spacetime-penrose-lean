module

public import JSPPenrose.ManifoldAEConstancy
public import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
Continuous local representatives of one measurable scalar agree on their
open overlaps. They define a single representative on the open domain.
Local differentiability then transfers to the assembled representative.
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

theorem exists_continuous_representative_of_open_local_representatives
    (domain : Set X) (function : X → ℝ)
    (hlocal : ∀ point ∈ domain, ∃ neighborhood : Set X, IsOpen neighborhood ∧
      point ∈ neighborhood ∧ neighborhood ⊆ domain ∧
      ∃ representative : X → ℝ, ContinuousOn representative neighborhood ∧
        representative =ᵐ[measure.restrict neighborhood] function) :
    ∃ representative : X → ℝ, ContinuousOn representative domain ∧
      representative =ᵐ[measure.restrict domain] function ∧
      ∀ neighborhood : Set X, IsOpen neighborhood → neighborhood ⊆ domain →
        ∀ localRepresentative : X → ℝ, ContinuousOn localRepresentative neighborhood →
          localRepresentative =ᵐ[measure.restrict neighborhood] function →
            EqOn representative localRepresentative neighborhood := by
  classical
  have hsubtype (point : domain) := hlocal point.val point.property
  choose neighborhood hopen hpoint hsubset localRepresentative hcontinuous hequal using hsubtype
  have hcompatible (first second : domain) :
      EqOn (localRepresentative first) (localRepresentative second)
        (neighborhood first ∩ neighborhood second) := by
    have hfirst : localRepresentative first =ᵐ[
        measure.restrict (neighborhood first ∩ neighborhood second)] function :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hequal first)
    have hsecond : localRepresentative second =ᵐ[
        measure.restrict (neighborhood first ∩ neighborhood second)] function :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hequal second)
    exact Measure.eqOn_open_of_ae_eq
      (Filter.EventuallyEq.trans hfirst (Filter.EventuallyEq.symm hsecond))
      ((hopen first).inter (hopen second))
      ((hcontinuous first).mono inter_subset_left)
      ((hcontinuous second).mono inter_subset_right)
  let representative : X → ℝ := fun point =>
    if hmember : point ∈ domain then localRepresentative ⟨point, hmember⟩ point else 0
  have hlocalEq (center : domain) : EqOn representative (localRepresentative center) (neighborhood center) := by
    intro point hmember
    have hdomain := hsubset center hmember
    change (if h : point ∈ domain then localRepresentative ⟨point, h⟩ point else 0) = _
    rw [dif_pos hdomain]
    exact hcompatible ⟨point, hdomain⟩ center ⟨hpoint ⟨point, hdomain⟩, hmember⟩
  have hresultContinuous : ContinuousOn representative domain := by
    intro point hdomain
    have hneighborhood : neighborhood ⟨point, hdomain⟩ ∈ 𝓝 point :=
      (hopen ⟨point, hdomain⟩).mem_nhds (hpoint ⟨point, hdomain⟩)
    have hlocalContinuous : ContinuousAt (localRepresentative ⟨point, hdomain⟩) point :=
      (hcontinuous ⟨point, hdomain⟩ point (hpoint ⟨point, hdomain⟩)).continuousAt hneighborhood
    have heventually : representative =ᶠ[𝓝 point] localRepresentative ⟨point, hdomain⟩ :=
      Filter.mem_of_superset hneighborhood (hlocalEq ⟨point, hdomain⟩)
    exact (hlocalContinuous.congr_of_eventuallyEq heventually).continuousWithinAt
  have hlocalAE (center : domain) : representative =ᵐ[measure.restrict (neighborhood center)] function := by
    have hlocalRepresentative : representative =ᵐ[measure.restrict (neighborhood center)]
        localRepresentative center :=
      (ae_restrict_mem (hopen center).measurableSet).mono (hlocalEq center)
    exact Filter.EventuallyEq.trans hlocalRepresentative (hequal center)
  obtain ⟨cover, hcountable, hcover⟩ := isOpen_iUnion_countable neighborhood hopen
  have hall : (⋃ center : domain, neighborhood center) = domain := by
    apply Subset.antisymm
    · exact iUnion_subset hsubset
    · intro point hdomain
      exact mem_iUnion.mpr ⟨⟨point, hdomain⟩, hpoint ⟨point, hdomain⟩⟩
  have hcovered : (⋃ center ∈ cover, neighborhood center) = domain := hcover.trans hall
  have hresultAE : representative =ᵐ[measure.restrict domain] function := by
    rw [← hcovered]
    exact (ae_eq_restrict_biUnion_iff neighborhood hcountable representative function).mpr
      (fun center _ => hlocalAE center)
  refine ⟨representative, hresultContinuous, hresultAE, ?_⟩
  intro other hother hopenDomain otherRepresentative hotherContinuous hotherAE
  have hrestricted : representative =ᵐ[measure.restrict other] function :=
    ae_restrict_of_ae_restrict_of_subset hopenDomain hresultAE
  exact Measure.eqOn_open_of_ae_eq
    (Filter.EventuallyEq.trans hrestricted (Filter.EventuallyEq.symm hotherAE))
    hother (hresultContinuous.mono hopenDomain) hotherContinuous

end JSPPenrose.ContinuousRepresentativeGluing

namespace JSPPenrose.ManifoldMixedGraph

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance representativeMeasurableSpace : MeasurableSpace M := borel M
local instance representativeBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_intrinsic_representative_of_local_representatives
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (domain : Set M) (function : M → ℝ) (order : ℕ∞ω)
    (hlocal : ∀ point ∈ domain, ∃ neighborhood : Set M, IsOpen neighborhood ∧
      point ∈ neighborhood ∧ neighborhood ⊆ domain ∧
      ∃ representative : M → ℝ, ContinuousOn representative neighborhood ∧
        representative =ᵐ[data.volume.restrict neighborhood] function ∧
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) order representative point) :
    ∃ representative : M → ℝ, ContinuousOn representative domain ∧
      representative =ᵐ[data.volume.restrict domain] function ∧
      ∀ point ∈ domain, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) order representative point := by
  letI : SecondCountableTopology M := endChart.secondCountableTopology
  letI : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  obtain ⟨representative, hcontinuous, hequal, hunique⟩ :=
    ContinuousRepresentativeGluing.exists_continuous_representative_of_open_local_representatives
      domain function (fun point hpoint => by
        obtain ⟨neighborhood, hopen, hmember, hsubset, localRepresentative, hlocalContinuous, hlocalEqual, _⟩ :=
          hlocal point hpoint
        exact ⟨neighborhood, hopen, hmember, hsubset, localRepresentative, hlocalContinuous, hlocalEqual⟩)
  refine ⟨representative, hcontinuous, hequal, ?_⟩
  intro point hpoint
  obtain ⟨neighborhood, hopen, hmember, hsubset, localRepresentative, hlocalContinuous, hlocalEqual, hsmooth⟩ :=
    hlocal point hpoint
  have hlocalEq := hunique neighborhood hopen hsubset localRepresentative hlocalContinuous hlocalEqual
  exact hsmooth.congr_of_eventuallyEq
    (Filter.mem_of_superset (hopen.mem_nhds hmember) hlocalEq)

end JSPPenrose.ManifoldMixedGraph
