import JSPPenrose.BendWindow

/-! The derivative and small radial error of the logarithmically cut time function. -/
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

def BendWindow.time (W : BendWindow b) (x : E) := W.χ ‖x‖ * b.time x

def BendWindow.space (W : BendWindow b) (x : E) : E :=
  x + (W.time x / (b.γ+1)) • b.p

def BendWindow.grad (W : BendWindow b) (x : E) : E :=
  W.χ ‖x‖ • b.p + (deriv W.χ ‖x‖ * b.time x * ‖x‖⁻¹) • x

theorem BendWindow.time_smooth (hx : 0 < ‖x‖) : ContDiffAt ℝ ∞ W.time x :=
  ((W.smooth _ hx).comp x (contDiffAt_norm ℝ (norm_pos_iff.mp hx))).mul
    b.time_smooth.contDiffAt

theorem BendWindow.space_smooth (hx : 0 < ‖x‖) : ContDiffAt ℝ ∞ W.space x :=
  contDiffAt_id.add (((W.time_smooth hx).div_const _).smul contDiffAt_const)

theorem BendWindow.grad_smooth (hx : 0 < ‖x‖) : ContDiffAt ℝ ∞ W.grad x := by
  have hn : ContDiffAt ℝ ∞ (fun z : E => ‖z‖) x := contDiffAt_norm ℝ (norm_pos_iff.mp hx)
  have hd : ContDiffAt ℝ ∞ (deriv W.χ) ‖x‖ := ((W.smooth _ hx).fderiv_right (by simp)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  exact (((W.smooth _ hx).comp x hn).smul contDiffAt_const).add
    ((((hd.comp x hn).mul b.time_smooth.contDiffAt).mul (hn.inv hx.ne')).smul contDiffAt_id)

theorem BendWindow.time_diff (hx : 0 < ‖x‖) (v : E) :
    fderiv ℝ W.time x v = ⟪W.grad x,v⟫ := by
  have h := ((W.smooth _ hx).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt
    x (radius_diff hx)
  have he := h.fun_mul (innerSL ℝ b.p).hasFDerivAt
  change fderiv ℝ (fun z => (W.χ ∘ (fun y : E => ‖y‖)) z * innerSL ℝ b.p z) x v = _
  rw [he.fderiv]
  simp only [grad,Boost.time,inner_add_left,real_inner_smul_left,Function.comp_apply]
  change W.χ ‖x‖ * ⟪b.p,v⟫ + ⟪b.p,x⟫ * (deriv W.χ ‖x‖ * (‖x‖⁻¹ * ⟪x,v⟫)) = _
  ring

theorem BendWindow.error (hx : 0 < ‖x‖) :
    ‖W.grad x - W.χ ‖x‖ • b.p‖ ≤ (b.γ-‖b.p‖)/4 := by
  rw [grad,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_inv,
    abs_of_pos hx,mul_assoc _ ‖x‖⁻¹,inv_mul_cancel₀ hx.ne',mul_one]
  have he : |b.time x| ≤ ‖b.p‖ * ‖x‖ := abs_real_inner_le_norm _ _
  refine le_trans (mul_le_mul_of_nonneg_left he (abs_nonneg _)) ?_
  rw [mul_comm ‖b.p‖,← mul_assoc]
  exact W.slow _ hx

end JSPPenrose.RestCorrection
