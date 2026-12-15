import JSPPenrose.EndOriginalRealization
import JSPPenrose.EuclideanAnnulus

/-! The zero set of a proper low level exhaustion is connected if every sufficiently small neighborhood contains a connected set spanning it. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson
open Filter Topology
variable {X : Type*} [TopologicalSpace X] [T2Space X]

lemma small_values {N : X → ℝ} (hc : Continuous N) (hl : Tendsto N (cocompact X) (𝓝 1))
    (hn : ∀ x, 0 ≤ N x) {U : Set X} (ho : IsOpen U) (hi : ∀ x, N x = 0 → x ∈ U) :
    ∃ a > (0:ℝ), ∀ x, N x ≤ a → x ∈ U := by
  obtain ⟨K,hK,h⟩ := mem_cocompact.mp
    (hl.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1))
  have hp (x) (hx : x ∈ K ∩ Uᶜ) : 0 < N x :=
    (hn x).lt_of_ne fun he => hx.2 (hi x he.symm)
  have hh : ∃ a > (0:ℝ), ∀ x ∈ K ∩ Uᶜ, a < N x := by
    by_cases he : (K ∩ Uᶜ).Nonempty
    · obtain ⟨x,hx,hm⟩ := (hK.inter_right ho.isClosed_compl).exists_isMinOn he hc.continuousOn
      exact ⟨_,half_pos (hp x hx),fun y hy => (half_lt_self (hp x hx)).trans_le (hm hy)⟩
    exact ⟨1,one_pos,fun x hx => (he ⟨x,hx⟩).elim⟩
  obtain ⟨a,ha,hb⟩ := hh
  refine ⟨min (1/2) a,lt_min (by norm_num) ha,fun x hx => ?_⟩
  have hk : x ∈ K := by
    by_contra h'
    exact (h h').not_ge (hx.trans (min_le_left _ _))
  by_contra hu
  exact (hb x ⟨hk,hu⟩).not_ge (hx.trans (min_le_right _ _))

lemma preconnected_zero [NormalSpace X] {N : X → ℝ} (hc : Continuous N)
    (hl : Tendsto N (cocompact X) (𝓝 1)) (hn : ∀ x, 0 ≤ N x)
    (h : ∀ a > (0:ℝ), ∃ S : Set X, IsPreconnected S ∧ {x | N x = 0} ⊆ S ∧
      ∀ x ∈ S, N x ≤ a) : IsPreconnected {x | N x = 0} := by
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed
    (isClosed_eq hc continuous_const)).mpr
  intro u v hu hv ht hd
  obtain ⟨U,V,hU,hV,hu',hv',hd'⟩ := normal_separation hu hv hd
  obtain ⟨a,ha,hb⟩ := small_values hc hl hn (hU.union hV)
    (fun x hx => union_subset_union hu' hv' (ht hx))
  obtain ⟨S,hs,hi,hS⟩ := h a ha
  rcases hs.subset_or_subset hU hV hd' (fun x hx => hb x (hS _ hx)) with h₁|h₂
  · exact Or.inl fun x hx => (ht hx).resolve_right
      (fun h => disjoint_left.mp hd' (h₁ (hi hx)) (hv' h))
  · exact Or.inr fun x hx => (ht hx).resolve_left
      (fun h => disjoint_left.mp hd' (hu' h) (h₂ (hi hx)))

end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
