import JSPPenrose.GrowthControl
import JSPPenrose.ControlledBend

/-! Fix all growth and speed constants before choosing a radius or deficit tolerance. -/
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


structure RepairParameters (S : Set FirstData) (B C δ : ℝ) : Prop where
  family : PositiveFamily S
  large : 6 < B
  positive : 0 < C
  growth : GrowthBound S (B+1) C
  speed : 0 < δ
  floor : ∀ s ∈ Icc (1:ℝ) 4, δ ≤ repairSpeed (B+1) C s

theorem PositiveFamily.parameters (hs : PositiveFamily S) (hB : 6 < B) :
    ∃ C δ : ℝ, RepairParameters S B C δ := by
  obtain ⟨C,hC,hg⟩ := hs.growth (B+1)
  obtain ⟨δ,hd,hf⟩ := repairSpeed_floor (B+1) C
  exact ⟨C,δ,hs,hB,hC,hg,hd,hf⟩

theorem RepairParameters.source (h : RepairParameters S B C δ)
    (hs : BentSplice g k m B R η S G K) (hR : 0 < R)
    (he : 0 < ε) (hx : R/2 < ‖x‖) (hu : ‖x‖ < (B+1)*R) :
    ε/R^3 * repairSpeed (B+1) C (‖x‖/R) ≤
      -coordinateSource (toTensor G) (toTensor K) (repairFactor (B+1) C R ε) x :=
  h.growth.scaled h.family he hR (hs.control x hx (by linarith)) hx hu

theorem RepairParameters.pays (h : RepairParameters S B C δ)
    (hs : BentSplice g k m B R (ε*δ) S G K) (hR : 0 < R) (he : 0 < ε)
    (hx : R ≤ ‖x‖) (hu : ‖x‖ ≤ 4*R) :
    ε*δ/R^3 ≤ -coordinateSource (toTensor G) (toTensor K) (repairFactor (B+1) C R ε) x := by
  have hp := h.source hs hR he (show R/2 < ‖x‖ by linarith)
    (hu.trans_lt (mul_lt_mul_of_pos_right (by linarith [h.large] : 4 < B+1) hR))
  rw [mul_div_right_comm]
  exact (mul_le_mul_of_nonneg_left (h.floor (‖x‖/R)
    ⟨(one_le_div hR).mpr hx,(div_le_iff₀ hR).mpr hu⟩) (by positivity)).trans hp

end JSPPenrose.RestCorrection
