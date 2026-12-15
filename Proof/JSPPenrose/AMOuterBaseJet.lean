import JSPPenrose.AMOuterFields

/-! Base of the derivative iteration from bounds for the ordinary two-jet. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

variable {S : Scale} {x : ℕ → SpatialPoint} {q k a b j : ℕ}
    {F G : Seq} {u v w : List I}

variable {T : Set SpatialPoint} {A B C : ℝ}

theorem uniform_two (h₀ : ∀ n, ∀ z ∈ T, |F n z| ≤ A)
    (h₁ : ∀ n, ∀ z ∈ T, ∀ i, |grad (F n) z i| ≤ B)
    (h₂ : ∀ n, ∀ z ∈ T, ∀ i j, |hess (F n) z i j| ≤ C) :
    Uniform F 2 T := by
  intro w hw
  match w with
  | [] => exact ⟨|A|,abs_nonneg _,Eventually.of_forall fun n z hz =>
      (h₀ n z hz).trans (le_abs_self _)⟩
  | [i] => exact ⟨|B|,abs_nonneg _,Eventually.of_forall fun n z hz =>
      (h₁ n z hz i).trans (le_abs_self _)⟩
  | [i,j] => exact ⟨|C|,abs_nonneg _,Eventually.of_forall fun n z hz =>
      (h₂ n z hz i j).trans (le_abs_self _)⟩
  | _::_::_::_ => simp at hw

theorem subsequence_all {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, P (φ n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  exact ⟨fun n => N+n,fun a b hab => Nat.add_lt_add_left hab _,fun n => hN (N+n) (Nat.le_add_right N n)⟩

end Higher

end JSPPenrose.AMOuter.Curvature
