import JSPPenrose.BrayHalfSurfacePrimitive
import JSPPenrose.BrayHalfSurfaceStable
import JSPPenrose.SearchStability

/-! The real primitives on different compact components need not have related constants. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Surf

open Bundle FiberBundle Filter Manifold Module Set
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

open TopologicalSpace
def part (p : S) : Opens S := by
  let : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace SurfacePoint S
  exact ⟨connectedComponent p,isOpen_connectedComponent⟩

instance partNonempty (p : S) : Nonempty (part p) := ⟨⟨p,mem_connectedComponent⟩⟩

instance partCompact [CompactSpace S] (p : S) : CompactSpace (part p) :=
  isCompact_iff_compactSpace.mp (isClosed_connectedComponent (x := p)).isCompact

instance partPreconnected (p : S) : PreconnectedSpace (part p) :=
  isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponent

omit [IsManifold (𝓡 2) ∞ S] in
theorem LocalPotentials.join {θ : S → S → ℝ} (h : LocalPotentials θ)
    (hl : ∀ p, ∃ f : part p → ℝ, ∀ q : part p,
      ∃ a, ∀ᶠ y : part p in 𝓝 q, θ q.1 y.1 = a + f y) :
    ∃ F : S → ℝ, Continuous F ∧ ∀ p, ∃ a, θ p =ᶠ[𝓝 p] fun y => a + F y := by
  classical
  choose f hf using hl
  have hex (s : Set S) (hs : s ∈ range (@connectedComponent S _)) :
      ∃ y, connectedComponent y = s := hs
  let r (p : S) := (hex (connectedComponent p) (mem_range_self p)).choose
  have hr (p : S) : connectedComponent (r p) = connectedComponent p :=
    (hex _ (mem_range_self p)).choose_spec
  let g (p y : S) := if hy : y ∈ part p then f p ⟨y,hy⟩ else 0
  let F := fun p => g (r p) p
  have he (p : S) (q : part (r p)) : F q.1 = f (r p) q := by
    have hh := (hr p).symm.trans (connectedComponent_eq q.2)
    have hs : r q.1 = r p := by
      unfold r
      congr 1
      exact funext fun _ => propext ⟨fun t => t.trans hh.symm,fun t => t.trans hh⟩
    unfold F
    rw [hs]
    exact dite_eq_left q.2
  have hl (p : S) : ∃ a, θ p =ᶠ[𝓝 p] fun y => a + F y := by
    have hp : p ∈ part (r p) := by
      change p ∈ connectedComponent (r p)
      rw [hr p]
      exact mem_connectedComponent
    let q : part (r p) := ⟨p,hp⟩
    obtain ⟨a,ha⟩ := hf (r p) q
    refine ⟨a,?_⟩
    change ∀ᶠ y in 𝓝 q.1, θ q.1 y = a + F y
    rw [← (part (r p)).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq q,Filter.eventually_map]
    filter_upwards [ha] with y hy
    exact hy.trans (congrArg (a + ·) (he p y).symm)
  refine ⟨F,continuous_iff_continuousAt.mpr fun p => ?_,hl⟩
  obtain ⟨a,ha⟩ := hl p
  apply ((h.smooth p).continuous.continuousAt.sub (continuousAt_const (y := a))).congr
  filter_upwards [ha] with y hy
  exact sub_eq_iff_eq_add'.mpr hy

end JSPPenrose.BrayHalf.Surf
