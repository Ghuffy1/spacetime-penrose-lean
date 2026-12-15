import JSPPenrose.ProfileDecay

/-! Subtraction, independence from compact changes, and matching leading profiles. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative


variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {f : E → Y} {P : ℝ → E → Y} {d : ℕ}

variable {g : E → Y} {Q : ℝ → E → Y}

theorem EndProfile.sub (h : EndProfile d f P) (k : EndProfile d g Q) :
    EndProfile d (fun x => f x - g x) (fun t x => P t x - Q t x) := by
  obtain ⟨r,hr,hs⟩ := h.scaled
  obtain ⟨u,_,hu⟩ := k.scaled
  refine ⟨fun x hx => (h.smooth x hx).sub (k.smooth x hx),
    max r u,hr.trans_le (le_max_left _ _),?_⟩
  intro t ht x hx
  have h₁ := (mul_le_mul_of_nonneg_right (le_max_left r u) ht.le).trans_lt hx
  have h₂ := (mul_le_mul_of_nonneg_right (le_max_right r u) ht.le).trans_lt hx
  rw [hs t ht x h₁,hu t ht x h₂,smul_sub]

theorem EndProfile.difference (h : EndProfile d f P) (k : EndProfile d g Q)
    (he : ∀ x : E, x ≠ 0 → P 0 x = Q 0 x) (n : ℕ) :
    DerivativeDecay n ((d:ℝ) + 1) (fun x => f x - g x) :=
  (h.sub k).improved (fun x hx => sub_eq_zero.mpr (he x hx)) n

theorem norm_scaled {r t : ℝ} {x : E} (ht : 0 < t) (hx : r*t < ‖x‖) :
    r < ‖t⁻¹ • x‖ := by
  rw [norm_undo ht,lt_div_iff₀ ht]
  exact hx

theorem EndProfile.change {s : ℝ} (h : EndProfile d f P) (he : ∀ x : E, s < ‖x‖ → f x = g x) :
    EndProfile d g P := by
  obtain ⟨r,hr,hs⟩ := h.scaled
  refine ⟨h.smooth,max r s,hr.trans_le (le_max_left _ _),?_⟩
  intro t ht x hx
  have h₁ := (mul_le_mul_of_nonneg_right (le_max_left r s) ht.le).trans_lt hx
  have h₂ := (mul_le_mul_of_nonneg_right (le_max_right r s) ht.le).trans_lt hx
  rw [← he _ (norm_scaled ht h₂),hs t ht x h₁]

theorem EndProfile.extended {r : ℝ} (hr : 0 < r)
    {g : TensorField} {Q : ℝ → TensorField} (h : EndProfile d g Q) :
    EndProfile d (toTensor (extend r g)) Q := h.change (s := 3*r)
  (fun x hx => (extend_equal hr g x hx).symm)

end JSPPenrose.RestCorrection
