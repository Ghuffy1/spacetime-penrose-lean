module

public import JSPPenrose.CompactTransverseNeighborhood
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
Local inverse charts along a compact embedded zero slice give one
injective open product neighborhood, represented by an actual open
partial homeomorphism with an explicitly fixed product source.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter Set Topology
open scoped Topology

variable {S M : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
  [TopologicalSpace M] [T2Space M]

theorem exists_compact_transverse_chart (family : ℝ × S → M)
    (localChart : S → OpenPartialHomeomorph (ℝ × S) M)
    (hinjectiveZero : Function.Injective (fun point => family (0, point)))
    (hlocalPoint : ∀ point, ((0 : ℝ), point) ∈ (localChart point).source)
    (hlocalFormula : ∀ point, EqOn family (localChart point) (localChart point).source) :
    ∃ radius > (0 : ℝ), ∃ chart : OpenPartialHomeomorph (ℝ × S) M,
      chart.source = Ioo (-radius) radius ×ˢ (univ : Set S) ∧
      (chart : ℝ × S → M) = family ∧
      chart.source ⊆ ⋃ point, (localChart point).source := by
  classical
  let covered : Set (ℝ × S) := ⋃ point, (localChart point).source
  have hcoveredOpen : IsOpen covered := isOpen_iUnion (fun point => (localChart point).open_source)
  have hzeroCovered (point : S) : ((0 : ℝ), point) ∈ covered :=
    mem_iUnion.mpr ⟨point, hlocalPoint point⟩
  have hnearCovered : ∀ᶠ parameter in 𝓝 (0 : ℝ),
      ∀ point : S, (parameter, point) ∈ covered := by
    have h := isCompact_univ.eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun parameter point => (parameter, point) ∈ covered)
      (fun point _ => hcoveredOpen.mem_nhds (hzeroCovered point))
    simpa only [mem_univ, forall_const] using h
  have hcontinuousZero (point : S) : ContinuousAt family (0, point) :=
    ((localChart point).continuousAt (hlocalPoint point)).congr
      ((hlocalFormula point).symm.eventuallyEq_of_mem
        ((localChart point).open_source.mem_nhds (hlocalPoint point)))
  have hlocalInjective (point : S) : ∃ interval : Set ℝ, ∃ neighborhood : Set S,
      interval ∈ 𝓝 (0 : ℝ) ∧ IsOpen neighborhood ∧ point ∈ neighborhood ∧
      Set.InjOn family (interval ×ˢ neighborhood) := by
    obtain ⟨interval, neighborhood, hintervalOpen, hintervalPoint,
        hneighborhoodOpen, hneighborhoodPoint, hproduct⟩ :=
      mem_nhds_prod_iff'.mp ((localChart point).open_source.mem_nhds (hlocalPoint point))
    refine ⟨interval, neighborhood, hintervalOpen.mem_nhds hintervalPoint,
      hneighborhoodOpen, hneighborhoodPoint, ?_⟩
    intro first hfirst second hsecond hequal
    apply (localChart point).injOn (hproduct hfirst) (hproduct hsecond)
    rw [← hlocalFormula point (hproduct hfirst), ← hlocalFormula point (hproduct hsecond)]
    exact hequal
  obtain ⟨interval, hinterval, hinjective⟩ :=
    exists_uniform_injective_interval_of_continuousAt family hcontinuousZero
      hinjectiveZero hlocalInjective
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hinterval hnearCovered)
  let domain : Set (ℝ × S) := Ioo (-radius) radius ×ˢ univ
  have hdomain : IsOpen domain := isOpen_Ioo.prod isOpen_univ
  have htime {parameter : ℝ} (hparameter : parameter ∈ Ioo (-radius) radius) :
      parameter ∈ interval ∧ ∀ point : S, (parameter, point) ∈ covered :=
    hball (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using abs_lt.mpr hparameter)
  have hdomainCovered : domain ⊆ covered := fun pair hpair => (htime hpair.1).2 pair.2
  have hdomainInjective : Set.InjOn family domain :=
    hinjective.mono (show domain ⊆ interval ×ˢ (univ : Set S) from
      fun pair hpair => ⟨(htime hpair.1).1, hpair.2⟩)
  have hcontinuous : ContinuousOn family domain := by
    intro pair hpair
    obtain ⟨point, hsource⟩ := mem_iUnion.mp (hdomainCovered hpair)
    exact (((localChart point).continuousAt hsource).congr
      ((hlocalFormula point).symm.eventuallyEq_of_mem
        ((localChart point).open_source.mem_nhds hsource))).continuousWithinAt
  have hopen : IsOpenMap (domain.domRestrict family) := by
    intro set hset
    have himageOpen : IsOpen (Subtype.val '' set : Set (ℝ × S)) :=
      hdomain.isOpenMap_subtype_val set hset
    apply isOpen_iff_forall_mem_open.mpr
    rintro image ⟨pair, hpair, rfl⟩
    obtain ⟨point, hsource⟩ := mem_iUnion.mp (hdomainCovered pair.property)
    let neighborhood := (localChart point).source ∩ Subtype.val '' set
    have hneighborhoodOpen : IsOpen neighborhood := (localChart point).open_source.inter himageOpen
    refine ⟨localChart point '' neighborhood, ?_,
      (localChart point).isOpen_image_of_subset_source hneighborhoodOpen inter_subset_left, ?_⟩
    · rintro _ ⟨original, horiginal, rfl⟩
      obtain ⟨originalSubtype, hmember, hequal⟩ := horiginal.2
      refine ⟨originalSubtype, hmember, ?_⟩
      change family originalSubtype = localChart point original
      rw [← hlocalFormula point horiginal.1]
      exact congrArg family hequal
    · refine ⟨pair, ⟨hsource, ?_⟩, ?_⟩
      · exact ⟨pair, hpair, rfl⟩
      · exact (hlocalFormula point hsource).symm
  let chart := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hdomainInjective.toPartialEquiv family domain) hcontinuous hopen hdomain
  exact ⟨radius, hradius, chart, rfl, rfl, hdomainCovered⟩

end

end JSPPenrose
