import JSPPenrose.MirrorTwins

/-! Truncations of the double are exactly obtained by folding onto one-ended truncations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior RestCorrection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {U F V K : Set M} {p q : M}

open SheetDouble
namespace MirrorCollar
variable (D : MirrorCollar data U) {s t : Bool} {z : D.Double} {x : closure U}

local notation "I₃" => (𝓡∂ 3)

open AsymptoticEnd OuterAtlas
variable {e : AsymptoticEnd M} {r b m : ℝ} {y : SpatialPoint}

variable (hr : e.radius ≤ r) (ht : e.outerTail r ⊆ U)
include ht

theorem twin_source_iff (s : Bool) (z : D.Double) :
    z ∈ (D.twin hr s).chart.source ↔ z ∈ D.half s ∧ D.folded z ∈ e.outerTail r := by
  constructor
  · intro h
    have ha := D.twin_half hr ht s h
    exact ⟨ha,by rw [← D.half_port (subset_closure ha)]; exact ((D.twin_source hr s z).mp h).2⟩
  rintro ⟨hs,hz⟩
  apply (D.twin_source hr s z).mpr
  exact ⟨D.half_source (subset_closure hs),by rw [D.half_port (subset_closure hs)]; exact hz⟩

theorem twin_outer (s : Bool) (hb : r ≤ b) (z : D.Double) :
    z ∈ chartOuterTail (D.twin hr s) b ↔ z ∈ D.half s ∧ D.folded z ∈ e.outerTail b := by
  constructor
  · rintro ⟨hh,hb'⟩
    obtain ⟨hs,hy⟩ := (D.twin_source_iff hr ht s z).mp hh
    change b < ‖e.chart (D.port s z)‖ at hb'
    rw [D.half_port (subset_closure hs)] at hb'
    exact ⟨hs,_,hb',e.chart.left_inv (e.outerTail_subset_source hr hy)⟩
  rintro ⟨hs,y,hy,he⟩
  have hty : y ∈ e.chart.target := by rw [e.chart_target]; exact (hr.trans hb).trans_lt hy
  refine ⟨(D.twin_source_iff hr ht s z).mpr ⟨hs,y,hb.trans_lt hy,he⟩,?_⟩
  change b < ‖e.chart (D.port s z)‖
  rw [D.half_port (subset_closure hs),← he,e.chart.right_inv hty]
  exact hy

omit ht in
theorem split_fold (hz : D.folded z ∈ U) : z ∈ D.half false ∨ z ∈ D.half true := by
  rcases D.half_split z false with hh|hh|hh
  · exact Or.inl hh
  · exact Or.inr ((D.half_flip z true).mp hh)
  exact Or.inl ((D.half_mem hh.1).mpr hz)

theorem twin_truncation (hb : r ≤ b) :
    twoEndTruncation (D.twin hr false) (D.twin hr true) b b = D.folded ⁻¹' (e.outerTail b)ᶜ := by
  ext z
  rw [twoEndTruncation,mem_compl_iff,mem_union,D.twin_outer hr ht false hb,
    D.twin_outer hr ht true hb,mem_preimage,mem_compl_iff]
  apply not_congr
  constructor
  · exact fun h => h.elim And.right And.right
  intro hz
  have hi : D.folded z ∈ e.outerTail r := by
    obtain ⟨y,hy,he⟩ := hz
    exact ⟨y,hb.trans_lt hy,he⟩
  exact (D.split_fold (ht hi)).imp (fun h => ⟨h,hz⟩) (fun h => ⟨h,hz⟩)

theorem twin_core :
    ((D.twin hr false).chart.source ∪ (D.twin hr true).chart.source)ᶜ =
      D.folded ⁻¹' (e.outerTail r)ᶜ := by
  ext z
  rw [mem_compl_iff,mem_union,D.twin_source_iff hr ht,D.twin_source_iff hr ht,
    mem_preimage,mem_compl_iff]
  apply not_congr
  constructor
  · exact fun h => h.elim And.right And.right
  intro hz
  exact (D.split_fold (ht hz)).imp (fun h => ⟨h,hz⟩) (fun h => ⟨h,hz⟩)

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
