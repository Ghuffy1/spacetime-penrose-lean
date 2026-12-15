import JSPPenrose.TraceRelaxedCompact

/-! A uniform negative margin on a compact set where the defining function is strictly negative on the relaxed level. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable {X : Type*} [TopologicalSpace X] {u : ℕ → X → ℝ} {k : ℝ}
  {Ω : Set X} {x : X}

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {r : Y → X} {φ : Y → ℝ} {K : Set Y}

theorem level_separation (hc : IsCompact K)
    (hr : ContinuousOn r K) (hφ : ContinuousOn φ K)
    (h : ∀ y ∈ K, r y ∈ relaxedLevel u Ω k → φ y < 0) :
    ∃ m, ∀ y ∈ K, r y ∈ nearLevel u Ω k m → φ y < -slack m := by
  let A := fun i => (K ∩ r ⁻¹' nearLevel u Ω k i) ∩ φ ⁻¹' Ici (-slack i)
  have ha : Antitone A := by
    intro i j hij y hy
    exact ⟨⟨hy.1.1,nearLevel_anti _ _ _ hij hy.1.2⟩,
      (neg_le_neg (slack_anti hij)).trans hy.2⟩
  have hcl (i : ℕ) : IsClosed (A i) :=
    (hφ.mono inter_subset_left).preimage_isClosed_of_isClosed
      (hr.preimage_isClosed_of_isClosed hc.isClosed isClosed_closure) isClosed_Ici
  have hd : ∀ y ∈ K, y ∉ ⋂ i, A i := by
    intro y hy hm
    have hu := h y hy (mem_iInter.mpr fun i => (mem_iInter.mp hm i).1.2)
    obtain ⟨i,hi⟩ := (slack_zero.eventually_lt_const (neg_pos.mpr hu)).exists
    exact (show -slack i ≤ φ y from (mem_iInter.mp hm i).2).not_gt
      (by linarith only [hi])
  obtain ⟨i,hi⟩ := compact_avoids_decreasing hc A ha hcl hd
  exact ⟨i,fun y hy hm => lt_of_not_ge fun hn => hi y hy ⟨⟨hy,hm⟩,hn⟩⟩

end JSPPenrose.FixedProfileJet.Exterior
