import JSPPenrose.AMOuterPocketExclude
import JSPPenrose.CutSectionFit

/-! The selected exterior has no compact clopen pocket and is connected. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum WallExterior
open scoped Classical
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {e : AsymptoticEnd X}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {E S : Set X} {x : X} {f g : X → ℝ}

namespace Section
variable (P : Section X) {W : CompactExhaustion X} [ConnectedSpace X]
    {hb : ((𝓡∂ 3).boundary X).Nonempty} {t : joint d e W}

theorem only_end (h : P.Fits hb t) {U V Z : Set X} (hu : IsClosed U)
    (hv : IsClosed V) (hcov : phase d (Joint.region hb t)ᶜ ⊆ U ∪ V)
    (hd : Disjoint U V) (hz : Z.Nonempty) (hc : IsCompact Zᶜ) (hs : Z ⊆ U) :
    phase d (Joint.region hb t)ᶜ ⊆ U := by
  let H := phase d (Joint.region hb t)ᶜ
  let K := H ∩ V
  let T := H ∩ U
  have hh : IsClosed H := phase_closed d _
  have hk : IsCompact K := hc.of_isClosed_subset (hh.inter hv)
    (fun _ hx hx' => disjoint_left.mp hd (hs hx') hx.2)
  have he : H = K ∪ T := by
    ext x
    constructor
    · intro hx
      exact (hcov hx).elim (fun h' => Or.inr ⟨hx,h'⟩) (fun h' => Or.inl ⟨hx,h'⟩)
    exact Or.rec And.left And.left
  have hk' : ∀ x ∈ K, 0 < P.f x := by
    intro x hx
    have hr (y) (hy : (-P.f) y = 0) : mvfderiv (I:=𝓡∂ 3) (-P.f) y ≠ 0 := by
      rw [mvfderiv_neg]
      exact neg_ne_zero.mpr (P.reg y (neg_eq_zero.mp hy))
    have hd' : Disjoint K T := disjoint_left.mpr fun _ ha hb =>
      disjoint_left.mp hd hb.2 ha.2
    exact neg_neg_iff_pos.mp (pocket_excludes_contact (K:=K) (p:=x) (F:=-P.f) e (Joint.minimum hb t)
      hk (hh.inter hu) hd' he P.smooth.neg hr
      (fun _ h' => neg_nonpos.mpr ((h.outside _).mpr h'.1)) hx)
  have hopen : IsOpen K := by
    have hh' : K = {x | 0 < P.f x} ∩ Uᶜ := by
      ext x
      constructor
      · exact fun hx => ⟨hk' _ hx,fun h' => disjoint_left.mp hd h' hx.2⟩
      intro hx
      have hp : x ∈ H := (h.outside x).mp (le_of_lt hx.1)
      exact ⟨hp,(hcov hp).resolve_left hx.2⟩
    rw [hh']
    exact (isOpen_lt continuous_const P.smooth.continuous).inter hu.isOpen_compl
  have hk0 : K = ∅ := by
    rcases isClopen_iff.mp ⟨hk.isClosed,hopen⟩ with h0|h0
    · exact h0
    obtain ⟨z,hz'⟩ := hz
    exact False.elim (disjoint_left.mp hd (hs hz') (show z ∈ K from h0.symm.subset trivial).2)
  intro x hx
  exact (hcov hx).resolve_right fun h' => (show x ∈ (∅ : Set X) from hk0.subset ⟨hx,h'⟩).elim

theorem selected_connected (h : P.Fits hb t) (hd : e.HasRequiredDecay d) :
    ConnectedSpace P.Outside := by
  obtain ⟨r,hr,hc,ha⟩ := e.exists_trim_avoiding_compact d hd (hb.mono e.boundary_subset) P.compact
  have hs : e.outerTail r ⊆ phase d (Joint.region hb t)ᶜ := by
    intro x hx
    exact (h.outside x).mp (le_of_not_ge (fun h' => ha h' hx))
  have hn := e.outerTail_nonempty r
  have he : {x | 0 ≤ P.f x} = phase d (Joint.region hb t)ᶜ := Set.ext h.outside
  change ConnectedSpace {x | 0 ≤ P.f x}
  rw [isConnected_iff_connectedSpace.symm,he]
  refine ⟨hn.mono hs,(isPreconnected_iff_subset_of_fully_disjoint_closed
    (phase_closed d _)).mpr ?_⟩
  intro U V hu hv hcov huv
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp
    (e.outerTail_isPreconnected hr) U V hu hv (hs.trans hcov)
      (by rw [huv.inter_eq,inter_empty]) with hU|hV
  · exact Or.inl (P.only_end h hu hv hcov huv hn hc hU)
  exact Or.inr (P.only_end h hv hu (hcov.trans (union_comm U V).subset) huv.symm hn hc hV)

end Section

end Robinson.Cuts
end JSPPenrose.FixedProfileJet.ExhaustionData
