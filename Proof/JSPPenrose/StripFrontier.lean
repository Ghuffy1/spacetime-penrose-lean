import JSPPenrose.SelectedComponent

/-! The frontier of the end component is exactly the full time minus one section, with no extra points. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    {p : M} {x : ℝ × S}
local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)

variable {U F V K O U' V' F' : Set M} {C κ d : ℝ}
    {altered : SmoothInitialData M} {r : ℝ} {e : OpenPartialHomeomorph M (ℝ × S)}

variable (L : SheetStrip data altered U F V C κ S)

variable {W : Set M} {q : M}


structure ExteriorSide (U F : Set M) : Prop where
  open_side : IsOpen U
  connected : IsConnected U
  inside : U ⊆ (𝓡∂ 3).interior M
  relative : ∀ p ∈ closure U, p ∈ closure Fᶜ → p ∈ U

namespace SheetStrip

theorem closure_time (hx : p ∈ L.e.source) :
    p ∈ closure U ↔ -1 ≤ (L.e p).1 := by
  constructor
  · intro hp
    by_contra! hlt
    obtain ⟨q,⟨hc,ht⟩,hq⟩ := mem_closure_iff_nhds.mp hp
      (L.e.source ∩ {q | (L.e q).1 < -1}) (inter_mem (L.e.open_source.mem_nhds hx)
        ((L.e.continuousAt hx).fst.eventually (gt_mem_nhds hlt)))
    exact (not_lt_of_ge ((L.region _ hc).mp hq).le) ht
  intro ht
  let t := (L.e p).1
  let z := (L.e p).2
  have hc : ContinuousAt (fun s : ℝ => (s,z)) t := continuousAt_id.prodMk continuousAt_const
  have hm : (t,z) ∈ L.e.target := L.e.map_source hx
  let g : ℝ → M := fun s => L.e.symm (s,z)
  have hg : ContinuousAt g t := (L.e.continuousAt_symm hm).comp (f:=fun s => (s,z)) hc
  have hv : g t = p := L.e.left_inv hx
  have ha : Tendsto g (𝓝[>] t) (𝓝 p) := by
    rw [ContinuousAt,hv] at hg
    exact hg.mono_left nhdsWithin_le_nhds
  apply mem_closure_iff_nhds.mpr
  intro N hN
  have he : ∀ᶠ s in 𝓝[>] t, (s,z) ∈ L.e.target :=
    (hc.eventually (L.e.open_target.eventually_mem hm)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hs,hy,hn⟩ := (show ∀ᶠ s in 𝓝[>] t, t < s from self_mem_nhdsWithin).and
    (he.and (ha.eventually hN)) |>.exists
  refine ⟨g s,hn,(L.region _ (L.e.map_target hy)).mpr ?_⟩
  rw [L.e.right_inv hy]
  exact ht.trans_lt hs

theorem frontier_time (ho : IsOpen U) (hx : p ∈ L.e.source) :
    p ∈ frontier U ↔ (L.e p).1 = -1 := by
  rw [frontier,ho.interior_eq,Set.mem_sdiff,L.closure_time hx,L.region _ hx,not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩

def slab := L.e.symm '' (Icc (-1:ℝ) 0 ×ˢ (univ : Set S))

theorem slab_iff : p ∈ L.slab ↔ p ∈ L.e.source ∧ (L.e p).1 ∈ Icc (-1:ℝ) 0 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hi := L.attached_box hx.1
    exact ⟨L.e.map_target hi,by rw [L.e.right_inv hi]; exact hx.1⟩
  exact fun hp => ⟨L.e p,⟨hp.2,mem_univ _⟩,L.e.left_inv hp.1⟩

variable [CompactSpace S]

theorem slab_compact : IsCompact L.slab :=
  (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    (L.e.continuousOn_symm.mono (fun _ hx => L.attached_box hx.1))

variable [T2Space M]

theorem closed_cover (h : ExteriorSide U F) (hp : p ∈ closure U) :
    p ∈ L.slab ∨ (p ∈ U ∧ p ∉ F) := by
  have hcov : U ⊆ L.slab ∪ Fᶜ := by
    intro z hz
    by_cases hf : z ∈ F
    · have hx := L.cover ⟨hz,hf⟩
      exact Or.inl (L.slab_iff.mpr ⟨hx,((L.region _ hx).mp hz).le,(L.trapped _ hx).mp hf⟩)
    exact Or.inr hf
  have hh := closure_mono hcov hp
  rw [closure_union,L.slab_compact.isClosed.closure_eq] at hh
  rcases hh with hs|hs
  · exact Or.inl hs
  have hu := h.relative _ hp hs
  by_cases hf : p ∈ F
  · have hx := L.cover ⟨hu,hf⟩
    exact Or.inl (L.slab_iff.mpr ⟨hx,((L.region _ hx).mp hu).le,(L.trapped _ hx).mp hf⟩)
  exact Or.inr ⟨hu,hf⟩

theorem frontier_iff (h : ExteriorSide U F) :
    p ∈ frontier U ↔ p ∈ L.e.source ∧ (L.e p).1 = -1 := by
  constructor
  · intro hp
    have hn : p ∉ U := by rw [frontier,h.open_side.interior_eq] at hp; exact hp.2
    have hx := (L.slab_iff.mp ((L.closed_cover h (frontier_subset_closure hp)).resolve_right
      (fun he => hn he.1))).1
    exact ⟨hx,(L.frontier_time h.open_side hx).mp hp⟩
  exact fun hx => (L.frontier_time h.open_side hx.1).mpr hx.2

end SheetStrip

end JSPPenrose.FixedProfileJet.ExhaustionData
