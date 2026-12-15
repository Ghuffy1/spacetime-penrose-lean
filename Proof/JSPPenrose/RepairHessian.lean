import JSPPenrose.RadialUnit
import JSPPenrose.RepairSlope

/-! The physical radial gradient and the radial and angular terms in the second derivatives. -/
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

def radialProject (n : E) (i j : I) := (1:CovariantTensor) i j - n i*n j

theorem repair_part (B C R ε : ℝ) (hx : 0 < ‖x‖) (j : I) :
    ∂ₑ j (repairFactor B C R ε) x =
      repairSlope B C R ε ‖x‖ * radialUnit x j :=
  part_radial hx (repairValue_deriv B C R ε _) j

theorem repair_second (B C R ε : ℝ) (hx : 0 < ‖x‖) (i j : I) :
    ∂ₑ i (∂ₑ j (repairFactor B C R ε)) x =
      -(ε/R^3) * deriv (repairSpeed B C) (‖x‖/R) * radialUnit x i * radialUnit x j +
      repairSlope B C R ε ‖x‖ * (radialProject (radialUnit x) i j / ‖x‖) := by
  have ht : ∂ₑ j (repairFactor B C R ε) =ᶠ[𝓝 x]
      fun y => repairSlope B C R ε ‖y‖ * radialUnit y j :=
    (continuous_norm.continuousAt.eventually_const_lt hx).mono fun _ hy =>
      repair_part B C R ε hy j
  have h := repairSlope_deriv B C R ε ‖x‖
  have hd : DifferentiableAt ℝ (fun z : E => repairSlope B C R ε ‖z‖) x :=
    h.differentiableAt.comp x (radius_diff hx).differentiableAt
  rw [partialDerivative_congr ht,partialDerivative_mul hd (radialUnit_diff hx j),
    part_radial hx h,part_radialUnit hx]
  rfl

end JSPPenrose.RestCorrection
