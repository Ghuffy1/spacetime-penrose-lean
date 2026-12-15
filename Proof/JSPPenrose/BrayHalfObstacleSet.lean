import JSPPenrose.BrayHalfWindow
import JSPPenrose.BrayHalfDirichlet

/-! Capacity of the maximal closed zero-expansion set via positive-level approximations. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfObstacleSetMeas : MeasurableSpace M := borel M
local instance BrayHalfObstacleSetBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {G : SmoothInitialData M} {K L H : Set M} {a d t δ : ℝ}
  {S : ClosedSurface M} {J : SheetReflection D}

def obstacle (D : SmoothInitialData M) : Set M :=
  {x | ∃ K : Set M, IsCompact K ∧ ExpansionBound D 0 0 K ∧ x ∈ K}

omit [T2Space M] in
theorem obstacle_contains (hc : IsCompact K) (he : ExpansionBound D 0 0 K) : K ⊆ obstacle D :=
  fun _ hx => ⟨K,hc,he,hx⟩

theorem Window.eq (h : Window D H) : obstacle D = supportRegion D 0 0 H := by
  apply Subset.antisymm
  · rintro x ⟨K,hK,he,hx⟩
    exact he.subset_region hK.isClosed ((h.2 K hK he).trans interior_subset) hx
  exact obstacle_contains (h.1.of_isClosed_subset (supportRegion_closed _ _ _ _)
    (supportRegion_subset _ _ _ h.1.isClosed)) (supportRegion_bound _ _ _ _)

theorem Window.compact (h : Window D H) : IsCompact (obstacle D) := by
  rw [h.eq]
  exact h.1.of_isClosed_subset (supportRegion_closed _ _ _ _)
    (supportRegion_subset _ _ _ h.1.isClosed)

theorem Window.expansion (h : Window D H) : ExpansionBound D 0 0 (obstacle D) := by
  rw [h.eq]
  exact supportRegion_bound _ _ _ _

theorem Window.inside (h : Window D H) : obstacle D ⊆ interior H :=
  h.2 _ h.compact h.expansion

theorem Window.avoid (h : Window D H) (hc : IsClosed K) (hd : Disjoint K (obstacle D)) :
    ∃ δ > (0:ℝ), ∀ t ≤ δ, Disjoint K (supportRegion D 0 t H) := by
  rw [h.eq] at hd
  obtain ⟨δ,hδ,he⟩ := supportRegion_right h.1.isClosed (h.1.inter_right hc)
    (hd.mono_left inter_subset_right)
  refine ⟨δ,hδ,fun t ht => Set.disjoint_left.mpr fun x hx he' => ?_⟩
  exact Set.disjoint_left.mp (he t (by rwa [zero_add]))
    ⟨supportRegion_subset _ _ _ h.1.isClosed he',hx⟩ he'

theorem Window.inner_levels (h : Window D H) :
    ∃ δ > (0:ℝ), ∀ t ≤ δ, supportRegion D 0 t H ⊆ interior H := by
  obtain ⟨δ,hδ,he⟩ := h.avoid isOpen_interior.isClosed_compl
    (Set.disjoint_left.mpr fun _ hx ht => hx (h.inside ht))
  exact ⟨δ,hδ,fun t ht _ hx => Classical.byContradiction fun hn =>
    Set.disjoint_left.mp (he t ht) hn hx⟩

theorem trial_exists [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hk : IsCompact K) (hs : frontier Ω ⊆ K) : ∃ f, Trial D Ω K f := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨L,hL,hkl⟩ := exists_compact_superset hk
  obtain ⟨P,hP,hlp⟩ := exists_compact_superset hL
  have hsub : closure Ω \ interior P ⊆ interior (Ω \ L) := by
    intro x hx
    rw [sdiff_eq,interior_inter,hL.isClosed.isOpen_compl.interior_eq]
    have hn : x ∉ L := fun hl => hx.2 (hlp hl)
    exact ⟨Classical.byContradiction fun ha => hn (interior_subset (hkl (hs ⟨hx.1,ha⟩))),hn⟩
  obtain ⟨f,h1,h0,hb⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡∂ 3)
    (isClosed_closure.sdiff isOpen_interior) hsub (n:=(⊤ : ℕ∞))
  have hz : ∀ x ∉ Ω, f x = 0 := fun x hx => h0 x (fun he => hx he.1)
  have ht : ∀ x ∈ closure Ω, x ∉ P → f x = 1 :=
    fun x hx hn => h1.self_of_nhdsSet x ⟨hx,fun hp => hn (interior_subset hp)⟩
  have hf : Transition Ω f := ⟨f.property,hb,hz,P,hP,ht⟩
  have hoff : Disjoint (tsupport (f : M → ℝ)) K := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [mem_interior_iff_mem_nhds.mp (hkl hx')] with y hy
    exact h0 y (fun he => he.2 hy)
  refine ⟨f,⟨⟨f.property,hb,hz⟩,?_,fun a ha => ⟨P,hP,fun x hx hn => ?_⟩⟩,?_,hoff⟩
  · have hc : tsupport (f : M → ℝ) ⊆ closure Ω :=
      closure_mono fun _ hx => Classical.byContradiction fun hn => hx (hz _ hn)
    intro x hx
    have hi : x ∈ interior Ω := Classical.byContradiction fun hn =>
      Set.disjoint_left.mp hoff hx (hs ⟨hc hx,hn⟩)
    exact interior_subset hi
  · rw [ht _ hx hn,sub_self]
    exact ha.le
  unfold FiniteEnergy
  simp_rw [sq]
  exact integrable_speed D hf (D.defining_gradient_norm_continuous _ hf.smooth)

theorem Window.near [SigmaCompactSpace M] (h : Window G H)
    (hs : frontier Ω ⊆ obstacle G) (hδ : 0 < δ) (D : SmoothInitialData M) :
    ∃ κ > (0:ℝ), ∀ t ∈ Icc (0:ℝ) κ,
      supportRegion G 0 t H ⊆ interior H ∧
      dirichlet D Ω (supportRegion G 0 t H) < dirichlet D Ω (obstacle G) + δ := by
  obtain ⟨f,hf,he⟩ := dirichlet_near (trial_exists D h.compact hs) hδ
  obtain ⟨a,ha,ha'⟩ := h.avoid (isClosed_tsupport _) hf.off
  obtain ⟨b,hb,hb'⟩ := h.inner_levels
  exact ⟨min a b,lt_min ha hb,fun t ht =>
    ⟨hb' t (ht.2.trans (min_le_right _ _)),(dirichlet_le
      (show Trial D Ω (supportRegion G 0 t H) f from
        ⟨hf.toEndCutoff,hf.finite,ha' t (ht.2.trans (min_le_left _ _))⟩)).trans_lt he⟩⟩

omit [T2Space M] in
theorem opposite_tail (hΩ : SmoothHalf J Ω S c) (hex : J.Exchanges c b) :
    ∃ s, Disjoint (chartOuterTail b s) Ω := by
  obtain ⟨s,hs⟩ := hΩ.tail
  refine ⟨s,Set.disjoint_left.mpr fun x hx h => ?_⟩
  have hm := (J.tail_exchange (J.exchange_reverse hex) s x).mpr hx
  have he : J.map x ∈ Ω := by simpa only [c.chart.left_inv hm.1] using hs (c.chart (J.map x)) hm.2
  exact hΩ.opposite x h he

end Diffuse

end JSPPenrose.BrayHalf

