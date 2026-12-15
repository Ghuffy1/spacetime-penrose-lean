import JSPPenrose.CompactRadial
import JSPPenrose.RepairSource

/-! The conformal source pays for the speed across the whole bounded transition. -/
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


variable {B C t m R ε r : ℝ} {x : E}

variable {g k : TensorField}

variable {S : Set FirstData} {d : FirstData} {n : E}

theorem GrowthBound.gain (h : GrowthBound S B C) (hs : PositiveFamily S)
    (hd : d ∈ S) (hn : ‖n‖ = 1) (ht : 1/2 ≤ t) (hu : t < B) :
    repairSpeed B C t ≤ sourceGain B C d n t := by
  have hi := repairSpeed_fast C (by linarith : 0 ≤ t) hu
  have he := h d hd n hn t ⟨ht,hu.le⟩
  have hw := radialWeight_pos (hs.positive d hd) hn
  unfold sourceGain
  linarith only [mul_le_mul_of_nonneg_right hi hw.le,
    mul_le_mul_of_nonneg_left he (repairSpeed_nonneg B C t)]

theorem GrowthBound.scaled (h : GrowthBound S B C) (hs : PositiveFamily S)
    (he : 0 < ε) (hr : 0 < R) (hd : firstData R g k x ∈ S)
    (hx : R/2 < ‖x‖) (hu : ‖x‖ < B*R) :
    ε/R^3 * repairSpeed B C (‖x‖/R) ≤ -coordinateSource g k (repairFactor B C R ε) x := by
  have hp : 0 < ‖x‖ := by linarith
  rw [repair_source g k B C he hr hp]
  exact mul_le_mul_of_nonneg_left (h.gain hs hd (radialUnit_norm hp)
    ((le_div_iff₀ hr).mpr (by linarith)) ((div_lt_iff₀ hr).mpr hu)) (by positivity)

end JSPPenrose.RestCorrection
