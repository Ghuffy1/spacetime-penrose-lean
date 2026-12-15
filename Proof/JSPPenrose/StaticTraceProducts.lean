import JSPPenrose.StaticTraceDerivatives

/-! Quadratic terms in the Ricci contraction in a static frame. -/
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

set_option maxHeartbeats 1600000 in
theorem StaticJet.nested_left (w z : V) :
    worldTrace (fun v => J.C (J.C v w) z) =
      (J.a^2+2*J.b^2)*⟪J.y,w.2⟫*⟪J.y,z.2⟫ := by
  simp [worldTrace,StaticJet.C,timeDir,spaceDir,spin,
    inner_sub_left,real_inner_smul_left,
    direction_dot,direction_self]
  simp only [dot_components,Fin.sum_univ_three]
  ring

set_option maxHeartbeats 1600000 in
theorem StaticJet.nested_right (w z : V) :
    worldTrace (fun v => J.C (J.C w v) z) =
      J.a^2*‖J.y‖^2*w.1*z.1 + J.b^2 *
        (⟪J.y,w.2⟫*⟪J.y,z.2⟫ - ‖J.y‖^2*⟪w.2,z.2⟫) := by
  simp [worldTrace,StaticJet.C,timeDir,spaceDir,spin,
    inner_sub_left,real_inner_smul_left,
    dot_direction]
  simp only [norm_components,dot_components,Fin.sum_univ_three]
  ring

set_option maxHeartbeats 1600000 in
theorem StaticJet.compose_left (w z : V) :
    worldTrace (fun v => J.C v (J.C w z)) =
      (J.a + 2*J.b) * (J.a*‖J.y‖^2*w.1*z.1 +
        J.b * (⟪J.y,w.2⟫*⟪J.y,z.2⟫ - ‖J.y‖^2*⟪w.2,z.2⟫)) := by
  simp [worldTrace,StaticJet.C,timeDir,spaceDir,spin,
    inner_add_right,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,direction_dot,direction_self]
  simp only [norm_components,dot_components,Fin.sum_univ_three,PiLp.smul_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 1600000 in
theorem StaticJet.compose_right (w z : V) :
    worldTrace (fun v => J.C w (J.C v z)) =
      J.a^2*‖J.y‖^2*w.1*z.1 + J.b^2 *
        (⟪J.y,w.2⟫*⟪J.y,z.2⟫ - ‖J.y‖^2*⟪w.2,z.2⟫) := by
  simp [worldTrace,StaticJet.C,timeDir,spaceDir,spin,
    inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,dot_direction,direction_dot]
  simp only [norm_components,dot_components,Fin.sum_univ_three,PiLp.smul_apply,smul_eq_mul]
  ring

end JSPPenrose.RestCorrection
