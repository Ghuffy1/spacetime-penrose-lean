import JSPPenrose.PlanePatch

/-! A rank-one spatial correction permits the same cutoff for time and space. -/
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

local notation "V" => World
local notation "∂ᵥ" => spacePart

variable (b : Boost) {x : E}

def Boost.denom (b : Boost) (w : E) := 1 + ⟪w,b.p⟫ / (b.γ + 1)

def Boost.tilt (b : Boost) (w : E) : E := (b.γ / b.denom w) • w

theorem Boost.denom_plane : b.denom b.p = b.γ := by
  rw [denom,real_inner_self_eq_norm_sq,show ‖b.p‖^2 = b.γ^2-1 by linarith [b.shell]]
  have := b.future
  field_simp
  ring

theorem Boost.tilt_plane : b.tilt b.p = b.p := by
  rw [tilt,b.denom_plane,div_self b.future.ne',one_smul]

theorem Boost.denom_ray (s : ℝ) : b.denom (s • b.p) = 1+s*(b.γ-1) := by
  have h := b.denom_plane
  rw [denom] at h
  rw [denom,real_inner_smul_left,mul_div_assoc]
  rw [show ⟪b.p,b.p⟫ / (b.γ+1) = b.γ-1 by linarith]

theorem Boost.denom_error (w v : E) : b.denom v - ‖w-v‖ ≤ b.denom w := by
  have hp := b.future
  have h := (abs_real_inner_le_norm (v-w) b.p).trans
    (mul_le_mul_of_nonneg_left (show ‖b.p‖ ≤ b.γ + 1 by linarith [b.p_lt]) (norm_nonneg _))
  rw [inner_sub_left,norm_sub_rev] at h
  have hh := (div_le_iff₀ (by positivity : 0 < b.γ+1)).mpr ((le_abs_self _).trans h)
  rw [sub_div] at hh
  unfold denom
  linarith

theorem Boost.denom_lt {w : E} {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1)
    (he : ‖w - s • b.p‖ ≤ (b.γ - ‖b.p‖)/4) :
    ‖w‖ < b.denom w := by
  have h₁ := b.denom_error w (s • b.p)
  rw [b.denom_ray] at h₁
  have h₂ := norm_le_norm_sub_add w (s • b.p)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs] at h₂
  have h₃ : b.γ - ‖b.p‖ ≤ 1 := by nlinarith [b.shell,norm_nonneg b.p,b.future]
  nlinarith only [h₁,h₂,he,b.p_lt,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h₃)]

theorem Boost.tilt_lt {w : E} (hw : ‖w‖ < b.denom w) : ‖b.tilt w‖ < b.γ := by
  have hd := (norm_nonneg _).trans_lt hw
  rw [tilt,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos b.future hd),div_mul_eq_mul_div,
    div_lt_iff₀ hd]
  exact mul_lt_mul_of_pos_left hw b.future

end JSPPenrose.RestCorrection
