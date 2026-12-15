import JSPPenrose.BrayHalfShellCharges

/-! Signed control of the entire scalar-curvature layer by the ADM flux. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}
variable {X Y C t ρ : ℝ}
open scoped Matrix.Norms.Elementwise
variable {G F : TensorField} {A B ε : ℝ}


def chargeError := 34992 * Real.pi + 22575672 * volume.real (band (1/2) 1)

namespace FieldShell
variable (h : FieldShell G R)
include h

theorem integral_defect (he : ε ≤ 1/100)
    (hj : ∀ x : SpatialPoint, R/2 ≤ ‖x‖ → ‖x‖ ≤ R → Jet G R ε x) :
    (∫ x in transition R, scalarCurvatureDivergence G x) -
      (22575672 * volume.real (band (1/2) 1)) * (R*ε^2) ≤
        ∫ x in transition R, curvature G x := by
  let Z := 22575672 * ε^2 / R^2
  have hb : Bornology.IsBounded (transition R) := band_bdd _ _
  have hR := h.positive
  have hc : IntegrableOn (curvature G) (transition R) :=
    (h.continuous_curvature.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hd : IntegrableOn (scalarCurvatureDivergence G) (transition R) :=
    (h.continuous_div.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hZ : IntegrableOn (fun _ => Z) (transition R) :=
    (continuousOn_const.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have heq : (22575672 * volume.real (band (1/2) 1)) * (R*ε^2) =
      ∫ _x in transition R, Z := by
    rw [setIntegral_const,smul_eq_mul,transition_vol hR]
    unfold Z
    field_simp
  rw [heq,← integral_sub hd hZ]
  apply setIntegral_mono_on (hd.sub hZ) hc (band_meas _ _)
  intro x hx
  have hl := (abs_le.mp ((hj x hx.1.le hx.2).defect he)).1
  change scalarCurvatureDivergence G x - Z ≤ curvature G x
  unfold Z
  linarith

theorem integral_lower (he : ε ≤ 1/100)
    (hj : ∀ x : SpatialPoint, R/2 ≤ ‖x‖ → ‖x‖ ≤ R → Jet G R ε x) :
    16*Real.pi*(admEnergyFlux G R - admEnergyFlux G (R/2)) -
      chargeError * (R*ε^2) ≤ ∫ x in transition R, curvature G x := by
  have hl : R/2 ≤ R := by linarith only [h.positive]
  have h₁ := (abs_le.mp (h.charge_bound hl le_rfl he hj)).1
  have h₂ := (abs_le.mp (h.charge_bound le_rfl hl he hj)).2
  refine le_trans ?_ (h.integral_defect he hj)
  rw [h.integral_div,chargeError]
  linarith

end FieldShell

end JSPPenrose.BrayHalf.Shell
