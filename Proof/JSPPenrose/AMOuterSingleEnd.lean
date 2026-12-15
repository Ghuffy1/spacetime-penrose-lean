import JSPPenrose.EndCompactification
import Mathlib.Topology.Order.IntermediateValue

/-! One topological end forces the compact core of any exterior chart to be nonempty.
A chart with empty core has two escaping directions separated by a coordinate sphere. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace JSPPenrose

open Manifold Set Metric
open scoped Topology ContDiff Manifold

/-- After removing any compact set, all points sufficiently far out belong to a single
connected component of the complement. This formulation also allows compact spaces. -/
def AtMostOneEnd (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ K : Set X, IsCompact K → ∃ L : Set X, IsCompact L ∧ K ⊆ L ∧
    ∀ x ∉ L, ∀ y ∉ L, y ∈ connectedComponentIn Kᶜ x

/-- A noncompact space with exactly one end in the compact exhaustion sense. -/
def HasOneEnd (X : Type*) [TopologicalSpace X] : Prop :=
  ¬ IsCompact (univ : Set X) ∧ AtMostOneEnd X

namespace AsymptoticEnd
variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] (e : AsymptoticEnd X)

theorem compactSet_nonempty_of_atMostOneEnd (h : AtMostOneEnd X) :
    e.compactSet.Nonempty := by
  by_contra h0
  have hs (x : X) : x ∈ e.chart.source := by
    rw [e.chart_source]
    exact fun hx => h0 ⟨x,hx⟩
  let f : X → ℝ := fun x => ‖e.chart x‖
  have hf : Continuous f := by
    have hc : Continuous e.chart := continuousOn_univ.mp
      (e.chart.continuousOn.mono fun x _ => hs x)
    exact hc.norm
  have hl (x : X) : e.radius < f x := by
    have ht := e.chart.map_source (hs x)
    rwa [e.chart_target] at ht
  have hv (t : ℝ) (ht : e.radius < t) : ∃ x, f x = t := by
    obtain ⟨v,hv⟩ := exists_norm_eq SpatialPoint (e.radius_pos.trans ht).le
    have ht' : v ∈ e.chart.target := by
      rw [e.chart_target]
      exact ht.trans_eq hv.symm
    refine ⟨e.chart.symm v,?_⟩
    change ‖e.chart (e.chart.symm v)‖ = t
    rwa [e.chart.right_inv ht']
  obtain ⟨r,hr⟩ := exists_gt e.radius
  let B := {v : SpatialPoint | r ≤ ‖v‖ ∧ ‖v‖ ≤ r}
  let K := e.chart.symm '' B
  have ht : B ⊆ e.chart.target := by
    rw [e.chart_target]
    exact fun _ hv => hr.trans_le hv.1
  have hk : IsCompact K := (isCompact_norm_band r r).image_of_continuousOn
    (e.chart.continuousOn_symm.mono ht)
  have he (x : X) (hx : f x = r) : x ∈ K :=
    ⟨e.chart x, ⟨hx.ge,hx.le⟩,e.chart.left_inv (hs x)⟩
  obtain ⟨L,hL,hKL,hconn⟩ := h K hk
  obtain ⟨z,hz⟩ := hv r hr
  have hne : L.Nonempty := ⟨z,hKL (he z hz)⟩
  obtain ⟨a,ha,ha'⟩ := hL.exists_isMinOn hne hf.continuousOn
  obtain ⟨b,hb,hb'⟩ := hL.exists_isMaxOn hne hf.continuousOn
  obtain ⟨s,hs₁,hs₂⟩ := exists_between (hl a)
  obtain ⟨t,ht₁⟩ := exists_gt (f b)
  obtain ⟨x,hx⟩ := hv s hs₁
  obtain ⟨y,hy⟩ := hv t ((hl b).trans ht₁)
  have hx' : x ∉ L := fun hw => hs₂.not_ge (hx ▸ (show f a ≤ f x from ha' hw))
  have hy' : y ∉ L := fun hw => ht₁.not_ge (hy ▸ (show f y ≤ f b from hb' hw))
  have hw : r ∈ Icc (f x) (f y) := by
    have hm : f a ≤ f z := ha' (hKL (he z hz))
    have hM : f z ≤ f b := hb' (hKL (he z hz))
    exact ⟨hx.trans_le (hs₂.le.trans (hm.trans_eq hz)),
      hz.symm.trans_le (hM.trans (ht₁.le.trans_eq hy.symm))⟩
  have hxK : x ∈ Kᶜ := fun hx => hx' (hKL hx)
  obtain ⟨w,hw',heq⟩ := isPreconnected_connectedComponentIn.intermediate_value
    (mem_connectedComponentIn hxK) (hconn x hx' y hy') hf.continuousOn hw
  exact (connectedComponentIn_subset Kᶜ x hw') (he w heq)

theorem compactSet_nonempty_of_hasOneEnd (h : HasOneEnd X) :
    e.compactSet.Nonempty :=
  e.compactSet_nonempty_of_atMostOneEnd h.2

end AsymptoticEnd
end JSPPenrose
