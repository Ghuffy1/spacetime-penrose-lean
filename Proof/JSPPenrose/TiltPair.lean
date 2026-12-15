import JSPPenrose.BoostTilt

/-! The spatial derivative is injective and pairs with the normalized slope by the rank-one formula. -/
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

def Boost.change (b : Boost) (w v : E) : E := v + (⟪w,v⟫ / (b.γ+1)) • b.p

theorem Boost.pair_change (w v : E) : ⟪w,b.change w v⟫ = b.denom w * ⟪w,v⟫ := by
  rw [change,inner_add_right,real_inner_smul_right,denom]
  ring

theorem Boost.change_injective {w : E} (h : ‖w‖ < b.denom w) :
    Function.Injective (b.change w) := by
  intro u v he
  have hd := (norm_nonneg _).trans_lt h
  have hp := congrArg (fun a : E => ⟪w,a⟫) he
  change ⟪w,b.change w u⟫ = ⟪w,b.change w v⟫ at hp
  rw [b.pair_change,b.pair_change] at hp
  have hw := mul_left_cancel₀ hd.ne' hp
  rw [change,change,hw] at he
  exact add_right_cancel he

theorem Boost.tilt_pairing {w : E} (h : ‖w‖ < b.denom w) (v : E) :
    ⟪b.tilt w,b.change w v⟫ = b.γ * ⟪w,v⟫ := by
  have hd := (norm_nonneg _).trans_lt h
  rw [tilt,real_inner_smul_left,b.pair_change,← mul_assoc,div_mul_cancel₀ _ hd.ne']

theorem Boost.tilt_smooth {w : E} (h : ‖w‖ < b.denom w) : ContDiffAt ℝ ∞ b.tilt w := by
  have hd : ContDiffAt ℝ ∞ b.denom w :=
    contDiffAt_const.add ((contDiffAt_id.inner ℝ contDiffAt_const).div_const _)
  exact (contDiffAt_const.div hd ((norm_nonneg _).trans_lt h).ne').smul contDiffAt_id

end JSPPenrose.RestCorrection
