import JSPPenrose.CutTransition

/-! Simultaneous selection of almost everywhere convergent subsequences on a countable cover. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {F : ℕ → Y → ℝ}

def HasLimit (F : ℕ → Y → ℝ) (φ : ℕ → ℕ) (y : Y) : Prop :=
  ∃ t : ℝ, Tendsto (fun n => F (φ n) y) atTop (𝓝 t)

def Extract (μ : Measure Y) (F : ℕ → Y → ℝ) (W : Set Y) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∀ᵐ y ∂μ, y ∈ W → HasLimit F (φ ∘ ψ) y


theorem diagonal {W : ℕ → Set Y} (h : ∀ n, Extract μ F (W n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ y ∂μ, y ∈ ⋃ n, W n → HasLimit F φ y := by
  let T := {p : ℕ → ℕ // StrictMono p}
  have he : ∀ n (p : T), ∃ q : T, ∀ᵐ y ∂μ, y ∈ W n → HasLimit F (p.val ∘ q.val) y := by
    intro n p
    obtain ⟨q,hq,hpq⟩ := h n p.val p.property
    exact ⟨⟨q,hq⟩,hpq⟩
  choose q hq using he
  let s : ℕ → T := Nat.rec ⟨id,strictMono_id⟩ (fun n p =>
    ⟨p.val ∘ (q n p).val,p.property.comp (q n p).property⟩)
  have hs (n j : ℕ) : (s (n+1)).val j = (s n).val ((q n (s n)).val j) := rfl
  let φ : ℕ → ℕ := fun n => (s n).val n
  have hm : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro n
    dsimp only [φ]
    rw [hs]
    exact (s n).property ((Nat.lt_succ_self n).trans_le ((q n (s n)).property.id_le _))
  have hr (k n : ℕ) (hkn : k ≤ n) (j : ℕ) :
      ∃ i ≥ j, (s n).val j = (s k).val i := by
    induction n, hkn using Nat.le_induction generalizing j with
    | base => exact ⟨j,le_rfl,rfl⟩
    | succ n _ ih =>
      obtain ⟨i,hi,hi'⟩ := ih ((q n (s n)).val j)
      exact ⟨i,((q n (s n)).property.id_le _).trans hi,(hs n j).trans hi'⟩
  refine ⟨φ,hm,?_⟩
  filter_upwards [ae_all_iff.mpr (fun n => hq n (s n))] with y hy
  intro hmem
  obtain ⟨k,hk⟩ := mem_iUnion.mp hmem
  obtain ⟨t,ht⟩ := hy k hk
  refine ⟨t,tendsto_def.mpr ?_⟩
  intro U hU
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually hU)
  filter_upwards [eventually_ge_atTop (k+1),eventually_ge_atTop N] with n hn hn'
  obtain ⟨i,hi,hi'⟩ := hr (k+1) n hn n
  change F ((s n).val n) y ∈ U
  rw [hi']
  exact hN i (hn'.trans hi)


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
