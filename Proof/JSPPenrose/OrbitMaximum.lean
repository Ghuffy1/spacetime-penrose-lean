import JSPPenrose.OrbitTimelike
import JSPPenrose.IntrinsicStrongMaximum

/-! Maximum and slab compactness on a positive region, allowing an unknown zero set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Orbit
variable {X : Type*} [TopologicalSpace X] {N : X → ℝ}

theorem upper [PreconnectedSpace X] (hc : Continuous N) (hl : Tendsto N (cocompact X) (𝓝 1))
    (hs : ∃ x, N x < 1)
    (hm : ∀ x, 0 < N x → (∀ y, N y ≤ N x) → ∀ᶠ y in 𝓝 x, N y = N x) :
    ∀ x, N x < 1 := by
  have no_max (x : X) (h : 1 ≤ N x) (hh : ∀ y, N y ≤ N x) : False := by
    let A := {y | N y = N x}
    have ho : IsOpen A := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      change N y = N x at hy
      have he : ∀ z, N z ≤ N y := fun z => (hh z).trans_eq hy.symm
      filter_upwards [hm y (zero_lt_one.trans_le (h.trans_eq hy.symm)) he] with z hz
      exact hz.trans hy
    have ha : IsClopen A := ⟨isClosed_eq hc continuous_const,ho⟩
    obtain ⟨y,hy⟩ := hs
    have hm' : N y = N x := show y ∈ A from (ha.eq_univ ⟨x,rfl⟩).symm ▸ mem_univ _
    exact hy.not_ge (h.trans_eq hm'.symm)
  have le (x : X) : N x ≤ 1 := by
    by_contra! h
    obtain ⟨K,hk,he⟩ := mem_cocompact.mp (hl.eventually_lt_const h)
    have hx : x ∈ K := by
      by_contra hn
      exact (lt_irrefl (N x)) (he hn)
    obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn ⟨x,hx⟩ hc.continuousOn
    exact no_max y (h.le.trans (hmax hx)) fun z => by
      by_cases hz : z ∈ K
      · exact hmax hz
      exact le_trans (le_of_lt (he hz)) (hmax hx)
  intro x
  exact (le x).lt_of_not_ge fun h => no_max x h (fun y => (le y).trans h)

theorem compact_slab (hc : Continuous N) (hl : Tendsto N (cocompact X) (𝓝 1))
    {a b : ℝ} (hb : b < 1) : IsCompact (N ⁻¹' Icc a b) := by
  obtain ⟨K,hk,he⟩ := mem_cocompact.mp (hl.eventually_const_lt hb)
  apply hk.of_isClosed_subset (isClosed_Icc.preimage hc)
  intro x hx
  by_contra h
  exact (lt_of_lt_of_le (he h) hx.2).false

end Robinson.Orbit
end JSPPenrose.FixedProfileJet.ExhaustionData
