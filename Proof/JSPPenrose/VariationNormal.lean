import JSPPenrose.VariationBalance

/-! Uniform limits of normal slice tests annihilate their area objective even for an unbounded class of variations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Separation
variable {ι : Type*} {f g : ι → ℝ} {r : ℝ}


variable {A S T : Type*}
variable {U : Submodule ℝ (A ⊕ S ⊕ T → ℝ)}

variable {c : ℝ} {h : T → ℝ}

def Approx (U : Submodule ℝ (A ⊕ S ⊕ T → ℝ)) (c : ℝ) (h : T → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ a k, Direction U c a 0 k 0 ∧
    (∀ x, |a x| ≤ ε) ∧ ∀ t, |h t - k t| ≤ ε

namespace Multipliers
variable (M : Multipliers U)
include M

lemma normal (hc : 0 < c) (H : Approx U c h) : M.area.L h = 0 := by
  have ht : ∀ ε : ℝ, 0 < ε → |M.area.L h| ≤ ε * (1 + M.active.mass / c) := by
    intro ε he
    obtain ⟨a,k,hk,ha,hh⟩ := H ε he
    have hb := M.compact hk
    rw [map_zero] at hb
    have hd := M.area.bound (f := h-k) hh
    rw [map_sub,M.unit,mul_one] at hd
    have hy := M.active.bound ha
    have heq : c * M.area.L k = - M.active.L a := by linarith only [hb]
    have hv : |M.area.L k| ≤ ε * M.active.mass / c := by
      rw [le_div_iff₀ hc,mul_comm,← abs_of_pos hc,← abs_mul,heq,abs_neg]
      exact hy
    have hu := abs_add_le (M.area.L h - M.area.L k) (M.area.L k)
    rw [sub_add_cancel] at hu
    refine hu.trans ((add_le_add hd hv).trans_eq ?_)
    ring
  have hp : 0 < 1 + M.active.mass / c := by have := M.active.nonnegative; positivity
  by_contra hx
  have he := abs_pos.mpr hx
  have hv := ht (|M.area.L h| / 2 / (1 + M.active.mass / c)) (by positivity)
  rw [div_mul_cancel₀ _ hp.ne'] at hv
  exact (half_lt_self he).not_ge hv

end Multipliers
end Robinson.Separation

end JSPPenrose.FixedProfileJet.ExhaustionData
