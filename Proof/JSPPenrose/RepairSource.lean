import JSPPenrose.RepairLaplacian
import JSPPenrose.RepairFormCost

/-! The source measured in physical coordinates with the normalized speed factored out. -/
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


def sourceGain (B C : ℝ) (d : FirstData) (n : E) (t : ℝ) :=
  deriv (repairSpeed B C) t * radialWeight d n +
    repairSpeed B C t * (radialDrift d n t - radialCost d n)

theorem repair_source (g k : TensorField) (B C : ℝ) (he : 0 < ε) (hR : 0 < R) (hx : 0 < ‖x‖) :
    -coordinateSource g k (repairFactor B C R ε) x =
      ε/R^3 * sourceGain B C (firstData R g k x) (radialUnit x) (‖x‖/R) := by
  rw [coordinateSource,repair_laplacian g k B C _ hR hx,repair_cost g k B C he hR hx,sourceGain]
  ring

end JSPPenrose.RestCorrection
