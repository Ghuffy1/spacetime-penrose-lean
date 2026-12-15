module

public import Mathlib.Topology.PartialHomeomorph.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
Local coordinate maps extend by the identity when their motion is supported
in a compact subset of the chart source. Continuity, injectivity and properness
then give a global closed embedding.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ChartLocalization

noncomputable section

open Filter Set Topology
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def localize (chart : PartialHomeomorph X Y) (coordinateMap : Y → Y) (point : X) : X := by
  classical
  exact if point ∈ chart.source then chart.symm (coordinateMap (chart point)) else point

theorem localize_of_mem (chart : PartialHomeomorph X Y) (coordinateMap : Y → Y) {point : X}
    (hpoint : point ∈ chart.source) :
    localize chart coordinateMap point = chart.symm (coordinateMap (chart point)) := by
  simp only [localize, ite_eq_left hpoint]

theorem localize_of_not_mem (chart : PartialHomeomorph X Y) (coordinateMap : Y → Y) {point : X}
    (hpoint : point ∉ chart.source) : localize chart coordinateMap point = point := by
  simp only [localize, ite_eq_right hpoint]

theorem localize_eq_self (chart : PartialHomeomorph X Y) (coordinateMap : Y → Y) {point : X}
    (hpoint : point ∈ chart.source) (hfixed : coordinateMap (chart point) = chart point) :
    localize chart coordinateMap point = point := by
  rw [localize_of_mem chart coordinateMap hpoint, hfixed, chart.left_inv hpoint]

theorem localize_mem_source (chart : PartialHomeomorph X Y) (coordinateMap : Y → Y)
    (hmaps : MapsTo coordinateMap chart.target chart.target) {point : X}
    (hpoint : point ∈ chart.source) : localize chart coordinateMap point ∈ chart.source := by
  rw [localize_of_mem chart coordinateMap hpoint]
  exact chart.map_target (hmaps (chart.map_source hpoint))

theorem localize_eq_self_off (chart : PartialHomeomorph X Y) (coordinateMap : Y → Y)
    {motionSet : Set X}
    (hfixed : ∀ point ∈ chart.source, point ∉ motionSet → coordinateMap (chart point) = chart point)
    {point : X} (hpoint : point ∉ motionSet) : localize chart coordinateMap point = point := by
  by_cases hsource : point ∈ chart.source
  · exact localize_eq_self chart coordinateMap hsource (hfixed point hsource hpoint)
  · exact localize_of_not_mem chart coordinateMap hsource

theorem localize_continuousOn (chart : PartialHomeomorph X Y) (coordinateMap : Y → Y)
    (hcontinuous : ContinuousOn coordinateMap chart.target)
    (hmaps : MapsTo coordinateMap chart.target chart.target) :
    ContinuousOn (localize chart coordinateMap) chart.source := by
  have hcomp : ContinuousOn (fun point => chart.symm (coordinateMap (chart point))) chart.source :=
    chart.continuousOn_symm.comp (hcontinuous.comp chart.continuousOn chart.mapsTo)
      (fun _ hpoint => hmaps (chart.map_source hpoint))
  exact hcomp.congr (fun point hpoint => localize_of_mem chart coordinateMap hpoint)

theorem localize_continuous [T2Space X] (chart : PartialHomeomorph X Y)
    (coordinateMap : Y → Y) (hsourceOpen : IsOpen chart.source)
    (hcontinuous : ContinuousOn coordinateMap chart.target)
    (hmaps : MapsTo coordinateMap chart.target chart.target)
    {motionSet : Set X} (hcompact : IsCompact motionSet) (hsource : motionSet ⊆ chart.source)
    (hfixed : ∀ point ∈ chart.source, point ∉ motionSet → coordinateMap (chart point) = chart point) :
    Continuous (localize chart coordinateMap) := by
  apply continuous_iff_continuousAt.mpr
  intro point
  by_cases hpoint : point ∈ chart.source
  · exact (localize_continuousOn chart coordinateMap hcontinuous hmaps point hpoint).continuousAt
      (hsourceOpen.mem_nhds hpoint)
  · have houtside : point ∉ motionSet := fun hmember => hpoint (hsource hmember)
    apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [hcompact.isClosed.isOpen_compl.mem_nhds houtside] with other hother
    exact localize_eq_self_off chart coordinateMap hfixed hother

theorem localize_injective (chart : PartialHomeomorph X Y) (coordinateMap : Y → Y)
    (hinjective : InjOn coordinateMap chart.target)
    (hmaps : MapsTo coordinateMap chart.target chart.target) :
    Function.Injective (localize chart coordinateMap) := by
  intro first second hequal
  by_cases hfirst : first ∈ chart.source
  · by_cases hsecond : second ∈ chart.source
    · have hcoordinates := congrArg chart hequal
      rw [localize_of_mem chart coordinateMap hfirst, localize_of_mem chart coordinateMap hsecond,
        chart.right_inv (hmaps (chart.map_source hfirst)),
        chart.right_inv (hmaps (chart.map_source hsecond))] at hcoordinates
      exact chart.injOn hfirst hsecond
        (hinjective (chart.map_source hfirst) (chart.map_source hsecond) hcoordinates)
    · have hmember := localize_mem_source chart coordinateMap hmaps hfirst
      rw [hequal, localize_of_not_mem chart coordinateMap hsecond] at hmember
      exact False.elim (hsecond hmember)
  · by_cases hsecond : second ∈ chart.source
    · have hmember := localize_mem_source chart coordinateMap hmaps hsecond
      rw [← hequal, localize_of_not_mem chart coordinateMap hfirst] at hmember
      exact False.elim (hfirst hmember)
    · rwa [localize_of_not_mem chart coordinateMap hfirst,
        localize_of_not_mem chart coordinateMap hsecond] at hequal

theorem isProperMap_of_identity_off_compact [T2Space X] [CompactlyCoherentSpace X]
    {function : X → X} (hcontinuous : Continuous function) {motionSet : Set X}
    (hcompact : IsCompact motionSet) (hfixed : ∀ point ∉ motionSet, function point = point) :
    IsProperMap function := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hcontinuous, fun compactSet hcompactSet => ?_⟩
  apply (hcompact.union hcompactSet).of_isClosed_subset
    (hcompactSet.isClosed.preimage hcontinuous)
  intro point hpoint
  change function point ∈ compactSet at hpoint
  by_cases hmotion : point ∈ motionSet
  · exact Or.inl hmotion
  · exact Or.inr (by rwa [hfixed point hmotion] at hpoint)

theorem localize_isProperMap [T2Space X] [CompactlyCoherentSpace X]
    (chart : PartialHomeomorph X Y) (coordinateMap : Y → Y) (hsourceOpen : IsOpen chart.source)
    (hcontinuous : ContinuousOn coordinateMap chart.target)
    (hmaps : MapsTo coordinateMap chart.target chart.target)
    {motionSet : Set X} (hcompact : IsCompact motionSet) (hsource : motionSet ⊆ chart.source)
    (hfixed : ∀ point ∈ chart.source, point ∉ motionSet → coordinateMap (chart point) = chart point) :
    IsProperMap (localize chart coordinateMap) :=
  isProperMap_of_identity_off_compact
    (localize_continuous chart coordinateMap hsourceOpen hcontinuous hmaps hcompact hsource hfixed)
    hcompact (fun _ hpoint => localize_eq_self_off chart coordinateMap hfixed hpoint)

theorem localize_isClosedEmbedding [T2Space X] [CompactlyCoherentSpace X]
    (chart : PartialHomeomorph X Y) (coordinateMap : Y → Y) (hsourceOpen : IsOpen chart.source)
    (hcontinuous : ContinuousOn coordinateMap chart.target)
    (hinjective : InjOn coordinateMap chart.target)
    (hmaps : MapsTo coordinateMap chart.target chart.target)
    {motionSet : Set X} (hcompact : IsCompact motionSet) (hsource : motionSet ⊆ chart.source)
    (hfixed : ∀ point ∈ chart.source, point ∉ motionSet → coordinateMap (chart point) = chart point) :
    IsClosedEmbedding (localize chart coordinateMap) := by
  apply IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
  exact ⟨localize_continuous chart coordinateMap hsourceOpen hcontinuous hmaps hcompact hsource hfixed,
    localize_injective chart coordinateMap hinjective hmaps,
    (localize_isProperMap chart coordinateMap hsourceOpen hcontinuous hmaps hcompact hsource hfixed).isClosedMap⟩

end

end JSPPenrose.ChartLocalization
