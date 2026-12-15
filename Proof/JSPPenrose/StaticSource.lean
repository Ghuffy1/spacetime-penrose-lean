import JSPPenrose.StaticDrift
import JSPPenrose.RepairTail
import JSPPenrose.RepairSource

/-! The signed source on the static end equals an explicit positive multiple of the radial gain. -/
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


theorem static_source (B C : ℝ) (hm : 0 < m) (hr : 0 < R) (he : 0 < ε)
    (hx : 0 < ‖x‖) (hs : g =ᶠ[𝓝 x] staticMetric m) (hk : k x = 0) :
    -coordinateSource g k (repairFactor B C R ε) x =
      ε/R^3 * (staticSize m ‖x‖)⁻¹ * tailGain B C (m/(2*R)) (‖x‖/R) := by
  have hv : k x = zeroTensorField x := hk
  rw [repair_source g k B C he hr hx,firstData_congr R hs hv,sourceGain,
    static_weight hm hx,static_drift hm hx hr,zero_cost,tailGain]
  ring

theorem static_source_pos (B : ℝ) (hC : 0 ≤ C) (hm : 0 < m) (hr : m ≤ R)
    (he : 0 < ε) (hx : R ≤ ‖x‖) (hs : g =ᶠ[𝓝 x] staticMetric m) (hk : k x = 0) :
    0 < -coordinateSource g k (repairFactor B C R ε) x := by
  have hR := hm.trans_le hr
  have hp := hR.trans_le hx
  rw [static_source B C hm hR he hp hs hk]
  exact mul_pos (mul_pos (by positivity) (inv_pos.mpr (staticSize_pos hm hp)))
    (tailGain_pos _ hC (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith))
      ((one_le_div hR).mpr hx))

theorem static_size_bound (hm : 0 < m) (hr : m ≤ r) :
    1/16 ≤ (staticSize m r)⁻¹ := by
  have hp := hm.trans_le hr
  rw [one_div,inv_le_inv₀ (by norm_num) (staticSize_pos hm hp)]
  have hu : potentialAt m r ≤ 1 := by
    rw [potentialAt,← div_eq_mul_inv,div_le_one hp]
    linarith
  have hl : 0 ≤ potentialAt m r := by unfold potentialAt; positivity
  exact (pow_le_pow_left₀ (by positivity) (show 1 + potentialAt m r ≤ 2 by linarith) 4).trans
    (by norm_num)

end JSPPenrose.RestCorrection
