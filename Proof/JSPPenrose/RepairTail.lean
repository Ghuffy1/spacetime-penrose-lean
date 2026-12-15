import JSPPenrose.RepairSpeed

/-! A positive flux gain on the static region with a uniform fourth-order lower bound on its tail. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal


variable {B C t : ℝ}

variable {c : ℝ}

def tailGain (B C c t : ℝ) :=
  deriv (repairSpeed B C) t + 2/(t+c) * repairSpeed B C t

theorem radial_gap (hc : 0 ≤ c) (hu : c ≤ 1/2) (ht : 0 < t) :
    1/(t+1)^2 ≤ 2/(t+c) - 2/(t+1) := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hu ht.le]

theorem tailGain_lower (B : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c) (hu : c ≤ 1/2) (ht : 0 < t) :
    1/(t+1)^2 * repairSpeed B C t ≤ tailGain B C c t := by
  have he := repairSpeed_deriv B C ht.le
  have hh := div_nonneg (repairRise_increasing hC B t) (sq_nonneg (t+1))
  unfold tailGain
  linarith only [he,hh,mul_le_mul_of_nonneg_right (radial_gap hc hu ht) (repairSpeed_nonneg B C t)]

theorem tailGain_pos (B : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c) (hu : c ≤ 1/2) (ht : 1 ≤ t) :
    0 < tailGain B C c t :=
  (mul_pos (one_div_pos.mpr (sq_pos_of_pos (by linarith : 0 < t+1)))
    (repairSpeed_pos B C ht)).trans_le (tailGain_lower B hC hc hu (one_pos.trans_le ht))

theorem tailGain_far (hB : 0 ≤ B) (hC : 0 ≤ C) (hc : 0 ≤ c) (hu : c ≤ 1/2)
    (ht : B+1 ≤ t) : 1/(t+1)^4 ≤ tailGain B C c t := by
  have he := tailGain_lower B hC hc hu (show 0 < t by linarith)
  rw [repairSpeed_late C hB ht,div_mul_div_comm,one_mul,← pow_add] at he
  exact he

end JSPPenrose.RestCorrection
