import JSPPenrose.RepairParameters
import JSPPenrose.StaticFourth

/-! Strict gain beyond the annular correction, including an inverse-fourth estimate in unscaled coordinates. -/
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

variable {G K : Field} {δ η : ℝ}


def repairSupply (G K : Field) (u : E → ℝ) (x : E) :=
  u x * margin G K x - 4 * coordinateSource (toTensor G) (toTensor K) u x

theorem BentSplice.outer_germ (hs : BentSplice g k m B R η S G K) (hx : B*R < ‖x‖) :
    toTensor G =ᶠ[𝓝 x] staticMetric m ∧ toTensor K x = 0 :=
  ⟨(continuous_norm.continuousAt.eventually_const_lt hx).mono fun y hy => (hs.outer y hy).1,
    (hs.outer x hx).2⟩

theorem RepairParameters.outside (h : RepairParameters S B C δ)
    (hs : BentSplice g k m B R η S G K) (hm : 0 < m) (hr : m ≤ R)
    (he : 0 < ε) (hx : 4*R < ‖x‖) :
    0 < repairSupply G K (repairFactor (B+1) C R ε) x := by
  rw [repairSupply,hs.vacuum x hx,mul_zero]
  have hp := hm.trans_le hr
  by_cases ht : ‖x‖ < (B+1)*R
  · have hz := h.source hs hp he (show R/2 < ‖x‖ by linarith) ht
    have hn := repairSpeed_pos (B+1) C ((one_le_div hp).mpr (by linarith : R ≤ ‖x‖))
    linarith only [(mul_pos (by positivity : 0 < ε/R^3) hn).trans_le hz]
  obtain ⟨ha,hb⟩ := hs.outer_germ (show B*R < ‖x‖ by linarith)
  linarith only [static_source_pos (B+1) h.positive.le hm hr he (by linarith : R ≤ ‖x‖) ha hb]

theorem RepairParameters.far (h : RepairParameters S B C δ)
    (hs : BentSplice g k m B R η S G K) (hm : 0 < m) (hr : m ≤ R)
    (he : 0 < ε) (hx : (B+2)*R ≤ ‖x‖) :
    ε*R/64 * ‖x‖ ^ (-(4:ℝ)) ≤ repairSupply G K (repairFactor (B+1) C R ε) x := by
  have hp := hm.trans_le hr
  have hu := (mul_lt_mul_of_pos_right (show 4 < B+2 by linarith [h.large]) hp).trans_le hx
  rw [repairSupply,hs.vacuum x hu,mul_zero]
  obtain ⟨ha,hb⟩ := hs.outer_germ (show B*R < ‖x‖ by linarith)
  have hl := static_source_far (show 0 ≤ B+1 by linarith [h.large]) h.positive.le hm hr he
    (by linarith : (B+1+1)*R ≤ ‖x‖) ha hb
  linarith

end JSPPenrose.RestCorrection
