import JSPPenrose.ShellEvaluation

/-! The loss in the dominant energy margin is bounded by three quadratic errors and the two errors in the linearized blend. -/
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

def deviation (A H : Field) (x : E) : ℝ := |margin (restore A) H x - flatMargin A H x|

def scalarLoss (A G Y : Field) (x : E) : ℝ :=
  |linearScalar Y x - (cut x * linearScalar A x + (1-cut x) * linearScalar G x)|

def vectorLoss (H L Z : Field) (x : E) : ℝ :=
  ‖flatVector Z x - (cut x • flatVector H x + (1-cut x) • flatVector L x)‖

def loss (A G Y H L Z : Field) (x : E) : ℝ :=
  deviation A H x + deviation G L x + deviation Y Z x +
    scalarLoss A G Y x / 2 + vectorLoss H L Z x

theorem momentum_triangle (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) (v w z : E) :
    ‖z‖ ≤ a * ‖v‖ + (1-a) * ‖w‖ + ‖z - (a • v + (1-a) • w)‖ := by
  have he := norm_add_le (a • v) ((1-a) • w)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ha,abs_of_nonneg (sub_nonneg.mpr hb)] at he
  linarith only [he,norm_sub_norm_le z (a • v + (1-a) • w)]

theorem weighted_margin (A H : Field) (x : E) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (h : 0 ≤ margin (restore A) H x) :
    - deviation A H x ≤ a * flatMargin A H x := by
  have he : -deviation A H x ≤ flatMargin A H x := by
    unfold deviation
    linarith only [h,le_abs_self (margin (restore A) H x - flatMargin A H x)]
  have hn : 0 ≤ deviation A H x := abs_nonneg _
  nlinarith only [mul_le_mul_of_nonneg_left he ha,mul_le_mul_of_nonneg_right hb hn]

theorem loss_controls {A G H L : Field} (Y Z : Field) (x : E)
    (hi : 0 ≤ margin (restore A) H x) (ho : 0 ≤ margin (restore G) L x) :
    -loss A G Y H L Z x ≤ margin (restore Y) Z x := by
  have ha := cut_nonneg x
  have hb := cut_le x
  have h₁ := weighted_margin A H x ha hb hi
  have h₂ := weighted_margin G L x (sub_nonneg.mpr hb) (by linarith only [ha]) ho
  have h₃ : flatMargin Y Z x - margin (restore Y) Z x ≤ deviation Y Z x := by
    unfold deviation
    rw [← neg_sub]
    exact neg_le_abs _
  have h₄ : (cut x * linearScalar A x + (1-cut x) * linearScalar G x) -
      linearScalar Y x ≤ scalarLoss A G Y x := by
    unfold scalarLoss
    rw [← neg_sub]
    exact neg_le_abs _
  have h₅ := momentum_triangle (cut x) ha hb (flatVector H x) (flatVector L x) (flatVector Z x)
  unfold loss vectorLoss
  unfold flatMargin at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,h₄,h₅]

end JSPPenrose.RestCorrection
