import JSPPenrose.BendGradient
import JSPPenrose.TiltPair

/-! The bent coordinates expand radius and pass the strict slope test throughout the transition. -/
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

variable {b : Boost} (W : BendWindow b) {x : E}

def BendWindow.tilt (W : BendWindow b) (x : E) := b.tilt (W.grad x)

theorem BendWindow.small (hx : 0 < ‖x‖) : ‖W.grad x‖ < b.denom (W.grad x) :=
  b.denom_lt (W.range _).1 (W.range _).2 (W.error hx)

theorem BendWindow.tilt_smooth (hx : 0 < ‖x‖) : ContDiffAt ℝ ∞ W.tilt x :=
  (b.tilt_smooth (W.small hx)).comp x (W.grad_smooth hx)

theorem BendWindow.space_diff (hx : 0 < ‖x‖) (v : E) :
    fderiv ℝ W.space x v = b.change (W.grad x) v := by
  have hd := (W.time_smooth hx).differentiableAt (by simp)
  have he := (hasFDerivAt_id (𝕜 := ℝ) x).fun_add
    ((hd.hasFDerivAt.const_smul (b.γ+1)⁻¹).smul_const b.p)
  have hs : W.space = fun y => id y + (((b.γ+1)⁻¹ • W.time) y • b.p) := by
    funext y
    rw [space,div_eq_inv_mul,Pi.smul_apply,smul_eq_mul,id_eq]
  rw [hs,he.fderiv]
  change v + ((b.γ+1)⁻¹ * fderiv ℝ W.time x v) • b.p = _
  rw [W.time_diff hx,Boost.change,div_eq_inv_mul]

theorem BendWindow.slope (hx : 0 < ‖x‖) : SliceSlope W.time W.space b.γ (W.tilt x) x := by
  have hh := W.small hx
  refine ⟨b.tilt_lt hh,?_,fun v => ?_⟩
  · intro u v h
    rw [W.space_diff hx,W.space_diff hx] at h
    exact b.change_injective hh h
  · rw [W.space_diff hx,W.time_diff hx]
    exact b.tilt_pairing hh _

theorem BendWindow.expands (x : E) : ‖x‖ ≤ ‖W.space x‖ := by
  have ha : 0 ≤ W.time x / (b.γ+1) * ⟪x,b.p⟫ := by
    rw [real_inner_comm,div_mul_eq_mul_div,time,mul_assoc]
    exact div_nonneg (mul_nonneg (W.range _).1 (mul_self_nonneg _))
      (by linarith [b.future])
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [space,norm_add_sq_real,real_inner_smul_right]
  linarith [sq_nonneg ‖(W.time x / (b.γ+1)) • b.p‖]

end JSPPenrose.RestCorrection
