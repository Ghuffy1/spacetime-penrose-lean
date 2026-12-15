import JSPPenrose.SecantInverse

/-! Differentiating the cubic weight in the conformal boundary law at a marginal face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


namespace Robinson.Moments.Feasible.Change
variable {S : Type*} [TopologicalSpace S] {z : S}
  {F G Q H : ℝ → S → ℝ} {a b c : ℝ}

lemma weighted (h : Change F z a) (k : Change Q z b) (u : Change H z c)
    (e₀ : F 0 z = 0) (h₀ : H 0 z = 0) (q₀ : ∀ y, Q 0 y = 1)
    (he : ∀ t y, Q t y ^ 3 * G t y = Q t y * F t y + H t y) :
    Change G z (a+c) := by
  have hq := (k.mul k).mul k
  have hi := hq.inv (by simp [q₀])
  have heq (t : ℝ) (y : S) (hp : Q t y ≠ 0) :
      (Q t y * Q t y * Q t y)⁻¹ * (Q t y * F t y + H t y) = G t y := by
    rw [← he,← sq,← pow_succ,inv_mul_cancel_left₀ (pow_ne_zero _ hp)]
  apply (hi.mul ((k.mul h).add u)).local_eq
    (Eventually.of_forall fun y => heq 0 y (by simp [q₀])) _ |>.congr
  · simp [e₀,h₀,q₀]
  exact (k.value.eventually_ne (by simp [q₀])).mono fun p hp => heq p.1 p.2 hp

end Robinson.Moments.Feasible.Change

end JSPPenrose.FixedProfileJet.ExhaustionData
