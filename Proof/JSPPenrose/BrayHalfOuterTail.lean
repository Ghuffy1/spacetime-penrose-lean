import JSPPenrose.BrayHalfPositiveExterior

/-! A fixed outer barrier for all competitors with a given end. -/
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

local instance BrayHalfOuterTailMeas : MeasurableSpace M := borel M
local instance BrayHalfOuterTailBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


variable {H O : Set M} {k E : ℝ}

theorem tail_exclusion [SigmaCompactSpace M]
    (h : EndOfHalf Ω c) (t : ℝ) (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (hz : ∀ x, D.secondFundamentalForm x = 0)
    (hq : 0 < q) (hg : TensorDecay 2 q (fun y => c.metricInCoordinates D y - 1)) :
    ∃ R : ℝ, ∀ W : Set M, chartOuterTail c t ⊆ W → ∀ p ∈ chartOuterTail c R,
      p ∈ W ∧ p ∉ residual D W (fun _ => 1) := by
  obtain ⟨a,ha⟩ := h.target
  obtain ⟨d,hd⟩ := h.proper
  let b := max (max 1 a) (max d t)
  have hb : 0 < b := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hab : a ≤ b := (le_max_right _ _).trans (le_max_left _ _)
  have hdb : d ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have htb : t ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨r,hr,hcond⟩ := chart_radial_condition c D hb
    (fun y hy => ha y (hab.trans_lt hy)) hq hg (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have hr' := hb.trans hr
  have hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (foliation c r) := by
    refine extendEnd_smooth c _ _ (truncated_smooth hr') (r:=r) ?_ (fun _ hy => truncated_low hy)
    exact fun x hx => (hd _ hx).mono fun _ hh hm => hh (tail_mono c (hdb.trans hr.le) hm)
  refine ⟨r+2,fun W ht p hp => ?_⟩
  have ht' : chartOuterTail c (r+1) ⊆ W :=
    (tail_mono c (show t ≤ r+1 by linarith only [htb,hr])).trans ht
  have hp' : p ∈ chartOuterTail c (r+1) := tail_mono c (by linarith : r+1 ≤ r+2) hp
  refine ⟨ht' hp',excludes_foliation D c (fun x _ => hi x) hF (a:=radialHeight (r+2)) ?_ ?_⟩
  · intro x hx
    have hxc := foliation_superlevel hr' hx
    have hrx := (show r < r+1 by linarith).trans hxc.2
    exact ⟨ht' hxc,hxc.1,radial_positive D hz hxc.1 (hr'.trans hrx) (hcond _ hrx.le)
      (foliation_source hxc)⟩
  rw [(foliation_source hp').eq_of_nhds]
  exact radialHeight_lt (by linarith only [hr']) hp.2


omit [T2Space M] in
theorem sdiff_end (h : EndOfHalf Ω c) (hc : IsCompact K) :
    EndOfHalf (Ω \ K) c := by
  obtain ⟨t,ht⟩ := h.tail
  obtain ⟨s,hs⟩ := escape h hc
  refine ⟨⟨max t s,fun x hx => ⟨ht (tail_mono _ (le_max_left _ _) hx), fun hK =>
    interior_subset (hs hK) (tail_mono _ (le_max_right _ _) hx)⟩⟩,fun r => ?_,h.proper,h.target⟩
  exact (h.compact r).of_isClosed_subset (isClosed_closure.sdiff (tail_open _ _))
    (sdiff_subset_sdiff_left (closure_mono sdiff_subset))

theorem PositiveExterior.large_window [SigmaCompactSpace M] (h : PositiveExterior D Ω H c q E) :
    ∃ O : Set M, Window D O ∧ H ⊆ O ∧
      ∀ K ⊆ H, IsClosed K → enclosed D (Ω \ K) ⊆ O := by
  obtain ⟨t,ht⟩ := (sdiff_end h.exterior h.window.1).tail
  obtain ⟨R,hr⟩ := tail_exclusion h.exterior t h.interior h.zero
    ((by norm_num : (0:ℝ) < 1/2).trans h.rate) h.decay
  refine ⟨H ∪ (closure Ω \ chartOuterTail c R),⟨h.window.1.union (h.exterior.compact R),
    fun L hl he => (h.window.2 L hl he).trans (interior_mono subset_union_left)⟩,
    subset_union_left,fun K hk hkc x hx => ?_⟩
  right
  refine ⟨closure_mono sdiff_subset (enclosed_subset _ _ hx),fun ht' => ?_⟩
  obtain ⟨hw,hn⟩ := hr (Ω \ K) (ht.trans (sdiff_subset_sdiff_right hk)) x ht'
  rcases hx with hx | hx
  · exact hx.2 ((h.isOpen.sdiff hkc).interior_eq.ge hw)
  exact hn hx.1

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

