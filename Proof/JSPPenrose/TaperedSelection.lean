import JSPPenrose.RealizedBudgetBand

/-! A common negative search level and a common positive cost for disjoint finite insertions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


universe u
open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M} {f : M → ℝ} {p : M}
    {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {H A K V W U : Set M} {σ : HorizonSign} {k a b μ χ η ε Δ cap C κ : ℝ}

open NormalCollarData EmbeddedSurface EmbeddedSurface.UnitNormalField

variable [T2Space M]

structure SelectedPair (data : SmoothInitialData M) (B : ConnectedComponents (BoundaryPoint M) → HorizonSign)
    (K : Set M) (b μ C : ℝ) where
  core : SearchCore data K b μ
  H : Set M
  A : Set M
  Hsub : H ⊆ K
  Asub : A ⊆ K
  k : ℝ
  domains : PairedDomains data B k k μ K H A
  V : Set M
  W : Set M
  sep : Disjoint V W
  left : supportRegion data 1 k H ⊆ V
  right : supportRegion data (-1) k A ⊆ W
  a : ℝ
  Δ : ℝ
  width : 0 < Δ
  threshold : -a ≤ k-Δ
  budget : TraceBudget data a
  κ : ℝ
  η : ℝ
  ε : ℝ
  accuracy : StripAccuracy C κ η ε
  first : RealizedBand data .future k Δ a μ η ε H V
  second : RealizedBand data .past k Δ a μ η ε A W
  result : SmoothInitialData M
  joined : JoinedOn data first.result second.result result first.support second.support

variable [SigmaCompactSpace M]

theorem SearchParameters.select_pair (h : SearchParameters data B f K b μ)
    (hr : SearchRegularity data B K b μ) (hc : 1 < C)
    (hp : ∀ p, 0 < constraintMargin data p) (ha : TraceAllowance data a) :
    Nonempty (SelectedPair data B K b μ C) := by
  obtain ⟨χ,hχ,hshift⟩ := h.core.shift_range
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hshift.positive ha.1)
  obtain ⟨hu,hd''⟩ := lt_min_iff.mp hd'
  have hk : -b ≤ -d := neg_le_neg (hu.le.trans hχ)
  have hn : -d < 0 := neg_neg_of_pos hd
  have hi : -χ < -d := neg_lt_neg hu
  obtain ⟨H,hH,hs⟩ := h.paired_domains
  obtain ⟨hf,hp'⟩ := hs (-d) hk hn
  have rf := hr .future _ _ hk hn hH hf
  obtain ⟨A,hA,ha'⟩ := hp' (hf.regular_front rf)
  have hdom := ha' (-d) hk hn
  have hps := hdom.past
  have rp := hr .past _ _ hk hn hA hps
  obtain ⟨V,W,ho,ho',hv,hw,hsep⟩ :=
    SeparatedNhds.of_isCompact_isCompact hf.compact_region hps.compact_region hdom.disjoint
  obtain ⟨κ,η,ε,hacc⟩ := StripAccuracy.choose hc
  obtain ⟨τ,hτ,h₁⟩ := hshift.realized hH hf hi rf hacc.delta ho hv
  obtain ⟨τ',hτ',h₂⟩ := hshift.realized hA hps hi rp hacc.delta ho' hw
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hd'' (lt_min (lt_add_of_pos_right d hτ)
    (lt_add_of_pos_right d hτ')))
  obtain ⟨hta,hts⟩ := lt_min_iff.mp ht'
  obtain ⟨hl,hl'⟩ := lt_min_iff.mp hts
  obtain ⟨F⟩ := h₁ t (t-d) ε (by simpa using ht.le) (by simpa using hl)
    (sub_pos.mpr ht) hacc.error
  obtain ⟨G⟩ := h₂ t (t-d) ε (by simpa using ht.le) (by simpa using hl')
    (sub_pos.mpr ht) hacc.error
  have hfg : Disjoint F.support G.support :=
    hsep.mono (F.location.trans inter_subset_left) (G.location.trans inter_subset_left)
  obtain ⟨Z,hz⟩ := F.budget.control.join G.budget.control hfg
  exact ⟨⟨h.core,H,A,hH,hA,-d,hdom,V,W,hsep,hv,hw,t,t-d,sub_pos.mpr ht,by linarith,
    ha.budget hp (hd.trans ht) hta.le,κ,η,ε,hacc,F,G,Z,hz⟩⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
