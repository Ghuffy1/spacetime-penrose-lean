import JSPPenrose.SearchShieldWidth
import JSPPenrose.PreparedComparison

/-! Localizing the original comparison to a compact core does not constrain the later choice of a large cut on the double. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] {data : SmoothInitialData M}
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] [T2Space N] {base : SmoothInitialData N}
    {s k b μ w a Δ δ : ℝ} {Ω C E L : Set M} {K H A F : Set N}

theorem separation_from_core (P : ExhaustionData data) (B : CommonPatch data base)
    (hc : SearchCore base K w μ) (hH : IsCompact H)
    (hb : b ≤ 0) (hd : 0 < Δ) (hδ : 0 ≤ δ) (hn : b+δ ≤ 0) (hl : -a ≤ b-Δ)
    (ho : SignedLeaves data s b Δ Ω C) (hw : SignedLeaves data (-s) k Δ Ω E)
    (he : IsClosed E) (hL : IsClosed L) (ha : IsClosed A) (hi : A ⊆ H)
    (hA : ExpansionBound base s (b+δ) A)
    (hg : L ⊆ B.map.source) (hK : ∀ p ∈ L, B.map p ∈ K → B.map p ∈ H)
    (hr : ∀ p ∈ Ω \ E, p ∈ L → B.map p ∉ A → L ∈ 𝓝 p)
    (hf : ∀ p ∈ Ω \ E, p ∉ C → p ∈ L ∧ B.map p ∉ supportRegion base s (b+δ) H) :
    Nonempty (SeparatedSign data Ω base s a) := by
  obtain ⟨r,hr'⟩ := P.outer_barrier.exists
  let Q := B.map '' (L ∩ P.cut r)
  have hQ : IsCompact Q :=
    ((P.cut_compact r).inter_left hL).image_of_continuousOn
      (B.map.continuousOn.mono fun _ hp => hg hp.1)
  have hsub : Q ∩ K ⊆ H := by
    rintro z ⟨⟨p,hp,rfl⟩,hz⟩
    exact hK p hp.1 hz
  have hreg := hc.extend_domain (s:=s) hH hQ hsub hn
  let R := supportRegion base s (b+δ) H
  have hint : ∀ p ∈ Ω, (𝓡∂ 3).IsInteriorPoint p := fun p _ => P.geom.interior p
  have hcmp : Nonempty (CollarComparison data Ω base (H ∪ Q) Rᶜ s (b-Δ) (b+δ)) := by
    refine ⟨⟨B,interior (P.cut r),E,Ω ∩ C,L,A,isOpen_interior,he,hL,ha,hi.trans subset_union_left,
      hA,hr' Ω s (b-Δ) (by linarith),hw.reversed hint hb hd,ho.assigned hint hd,?_,?_,?_⟩⟩
    · intro p hp hpl
      exact ⟨hg hpl,Or.inr ⟨p,⟨hpl,interior_subset hp.1.2⟩,rfl⟩⟩
    · exact fun p hp => hr p ⟨hp.1.1,hp.2⟩
    · exact fun p hp hn' => hf p ⟨hp.1.1,hp.2⟩ (fun hv => hn' ⟨hp.1.1,hv⟩)
  obtain ⟨cmp⟩ := hcmp
  exact ⟨⟨H ∪ Q,Rᶜ,b-Δ,b+δ,hl,by linarith,cmp,by rw [hreg]; exact disjoint_compl_left⟩⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
