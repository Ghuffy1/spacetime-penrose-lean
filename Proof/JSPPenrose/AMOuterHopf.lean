import JSPPenrose.AMOuterHopfMinimum

/-! A strict transverse contact on the obstacle is impossible. No boundary regularity of the tested closed set is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

namespace Hopf

theorem Touch.impossible {s : ℝ} {U : Set M} (h : Touch S p f g) (hc : IsClosed S)
    (hi : FreeBarrier D S) (hl : LinearBound D s f g p) (he : EdgeBarrier D S U)
    (hp : p ∈ S) (hu : p ∈ U) : False := by
  have hb := h.lower hc hi hl
  have hf := final_bend D h.smooth h.test h.regular h.transverse h.test_zero
  have ht : Tendsto (fun a : ℝ => 2*a) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (show Continuous (fun a : ℝ => 2*a) from continuous_const.mul continuous_id').tendsto 0
  obtain ⟨ε,hε,hsmall⟩ := Metric.mem_nhds_iff.mp (hf.and (ht.eventually hb))
  obtain ⟨a,ha,haε⟩ := exists_between hε
  obtain ⟨ha',hl'⟩ := hsmall (show a ∈ ball (0:ℝ) ε by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ha]; exact haε)
  obtain ⟨L,hr,hn⟩ := ha' ha
  have ht' := hl' (mul_pos (by norm_num) ha)
  apply hn.not_ge
  have hp' := h.signs.self_of_nhds.2.1.mp h.zero
  apply he p hp' hu hp _ (bend_smooth h.smooth h.test a L)
    (by rw [bend_eq,h.zero,h.test_zero]; ring) hr
  have hh : Continuous (fun z => 1 + L*g z) := continuous_const.add (continuous_const.mul h.test.continuous)
  have hv : ∀ᶠ z in 𝓝 p, 1 + L*g z ∈ Ioo (0:ℝ) 2 :=
    hh.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by simp [h.test_zero]) (by norm_num [h.test_zero]))
  filter_upwards [h.signs,ht',hv] with z hz ht hv hs hn'
  rw [bend_eq,sub_pos]
  obtain ⟨h0,h1,hg⟩ := hz
  rcases lt_trichotomy (g z) 0 with hgz | hgz | hgz
  · exact (mul_neg_of_pos_of_neg ha (mul_neg_of_neg_of_pos hgz hv.1)).trans_le h0
  · rw [hgz,zero_mul,mul_zero]
    exact lt_of_le_of_ne h0 fun hh => (hg hs (h1.mp hh.symm) hn').ne hgz
  · apply lt_of_lt_of_le _ (ht hs)
    rw [show 2*a*g z = a*(g z * 2) by ring]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hv.2 hgz) ha

end Hopf

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
