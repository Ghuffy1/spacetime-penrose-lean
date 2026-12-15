import JSPPenrose.TraceLevelTest

/-! Sublevels of the lower relaxed limit on a prescribed open side, defined using a countable family of closed sets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable {X : Type*} [TopologicalSpace X] {u : ℕ → X → ℝ} {k : ℝ}
  {Ω : Set X} {x : X}

def slack (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem slack_pos (n : ℕ) : 0 < slack n := by unfold slack; positivity

theorem slack_anti : Antitone slack := fun i j hij =>
  one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem slack_zero : Tendsto slack atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def nearLevel (u : ℕ → X → ℝ) (Ω : Set X) (k : ℝ) (n : ℕ) : Set X :=
  closure {x | x ∈ Ω ∧ ∃ i ≥ n, u i x ≤ k + slack n}

def relaxedLevel (u : ℕ → X → ℝ) (Ω : Set X) (k : ℝ) : Set X :=
  ⋂ n, nearLevel u Ω k n

theorem nearLevel_anti (u : ℕ → X → ℝ) (Ω : Set X) (k : ℝ) :
    Antitone (nearLevel u Ω k) := by
  intro i j h
  exact closure_mono fun _ ⟨hp,m,hm,hb⟩ =>
    ⟨hp,m,h.trans hm,hb.trans (add_le_add_right (slack_anti h) _)⟩

theorem relaxedLevel_closed (u : ℕ → X → ℝ) (Ω : Set X) (k : ℝ) :
    IsClosed (relaxedLevel u Ω k) :=
  isClosed_iInter fun _ => isClosed_closure

theorem relaxedLevel_closure (u : ℕ → X → ℝ) (Ω : Set X) (k : ℝ) :
    relaxedLevel u Ω k ⊆ closure Ω :=
  (iInter_subset (nearLevel u Ω k) 0).trans (closure_mono fun _ h => h.1)

theorem relaxedLevel_approx (hx : x ∈ relaxedLevel u Ω k)
    {b : ℝ} (hb : k < b) {V : Set X} (hV : V ∈ 𝓝 x) (N : ℕ) :
    ∃ i ≥ N, ∃ p ∈ V, p ∈ Ω ∧ u i p ≤ b := by
  obtain ⟨j,hj,hs⟩ := ((eventually_ge_atTop N).and
    (slack_zero.eventually_lt_const (sub_pos.mpr hb))).exists
  obtain ⟨p,hp,hΩ,i,hi,hu⟩ := mem_closure_iff_nhds.mp (mem_iInter.mp hx j) V hV
  exact ⟨i,hj.trans hi,p,hp,hΩ,hu.trans (by linarith only [hs])⟩

end JSPPenrose.FixedProfileJet.Exterior
