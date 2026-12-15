import JSPPenrose.StaticTraceProducts

/-! Reduction of the vacuum equations to their time, spatial and radial coefficients. -/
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


variable (J : StaticJet)

def StaticJet.timeRic (J : StaticJet) :=
  3*J.a₀ + ‖J.y‖^2 * (J.a₁ + J.a^2 + 2*J.a*J.b)

def StaticJet.spaceRic (J : StaticJet) :=
  -J.a₀ - 4*J.b₀ - ‖J.y‖^2 * (J.b₁ + J.a*J.b + 2*J.b^2)

def StaticJet.rayRic (J : StaticJet) := -J.a₁ - J.b₁ + J.a*J.b - J.a^2

theorem StaticJet.ricci (w z : V) :
    worldTrace (fun v => J.curve v w z) = J.timeRic * w.1 * z.1 +
      J.spaceRic * ⟪w.2,z.2⟫ + J.rayRic * ⟪J.y,w.2⟫ * ⟪J.y,z.2⟫ := by
  unfold curve
  rw [worldTrace_sub,worldTrace_add,worldTrace_add,worldTrace_sub,worldTrace_sub,
    J.first_trace,J.second_trace,J.nested_left,J.nested_right,J.compose_left,J.compose_right]
  unfold timeRic spaceRic rayRic
  ring

theorem StaticJet.ricci_flat (ht : J.timeRic = 0) (hs : J.spaceRic = 0) (hr : J.rayRic = 0) :
    RicciFlat J.curve := by
  refine ⟨J.linear,J.anti,J.skew,fun w z => ?_⟩
  simp [J.ricci,ht,hs,hr]

end JSPPenrose.RestCorrection
