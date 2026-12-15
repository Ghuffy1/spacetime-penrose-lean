import JSPPenrose.BrayHalfShellFlux

/-! The coordinate flux at either endpoint of the transition annulus. -/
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


theorem Jet.flux_bound (hj : Jet G R ε x) (he : ε ≤ 1/100) (hx : 0 < ‖x‖)
    (hsymm : ∀ y i j, G y i j = G y j i) :
    ‖scalarCurvatureFluxIntegrand G x - energyFluxIntegrand G x‖ ≤
      4374 * ε^2 / R := by
  have hε := (norm_nonneg _).trans hj.value
  have hi := (inverse_bounds (hj.det he).ne' hj.value he).2
  have hp (i : SpatialIndex) :=
    norm_scalarCurvatureFluxVector_sub_energyFluxVector_le
      (hj.smooth.differentiableAt (by simp)) hsymm (hj.inverse he) i
  have hh (i : SpatialIndex) : ‖scalarCurvatureFluxVector G x i - energyFluxVector G x i‖ ≤
      243 * (6*ε) * (ε/R) :=
    (hp i).trans (mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num)) hj.first
      (norm_nonneg _) (by positivity))
  exact (norm_scalarCurvatureFluxIntegrand_sub_energyFluxIntegrand_le hx hh).trans_eq (by ring)

namespace FieldShell
variable (h : FieldShell G R)
include h

theorem continuous_energy : ContinuousOn (energyFluxIntegrand G) {x | R/3 < ‖x‖} := by
  have heq : energyFluxIntegrand G =
      fun y => ∑ i, energyFluxVector G y i * (y i / ‖y‖) := funext (energyFluxIntegrand_eq_vector G)
  rw [heq]
  intro x hx
  have hR := h.positive
  change R/3 < ‖x‖ at hx
  have hn : x ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < R/3).trans hx)
  exact (continuousAt_radialContraction
    (fun i => (contDiffAt_energyFluxVector (h.smooth _ hx) i).continuousAt) hn).continuousWithinAt

theorem continuous_radial : ContinuousOn (scalarCurvatureFluxIntegrand G) {x | R/3 < ‖x‖} := by
  intro x hx
  have hR := h.positive
  change R/3 < ‖x‖ at hx
  have hn : x ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < R/3).trans hx)
  exact (continuousAt_radialContraction (fun i => (contDiffAt_scalarCurvatureFluxVector
    (h.smooth _ hx) (h.nonsingular _ hx) i).continuousAt) hn).continuousWithinAt

theorem charge_bound (hl : R/2 ≤ r) (hu : r ≤ R) (he : ε ≤ 1/100)
    (hj : ∀ x : SpatialPoint, R/2 ≤ ‖x‖ → ‖x‖ ≤ R → Jet G R ε x) :
    |coordinateSphereIntegral r (scalarCurvatureFluxIntegrand G) -
      16*Real.pi*admEnergyFlux G r| ≤ 17496 * Real.pi * (R*ε^2) := by
  have hR := h.positive
  have hr : 0 < r := by linarith
  have hi : R/3 < r := by linarith
  rw [admEnergyFlux,mul_div_cancel₀ _ (by positivity : 16*Real.pi ≠ 0),
    ← coordinateSphereIntegral_sub _ _ _ (integrable_on_coordinateSphere h.continuous_radial hr hi)
      (integrable_on_coordinateSphere h.continuous_energy hr hi),← Real.norm_eq_abs]
  have hp (v : SpatialUnitSphere) := norm_coordinateSpherePoint hr.le v
  refine (norm_coordinateSphereIntegral_le r _ (bound:=4374 * ε^2 / R) ?_).trans ?_
  · intro v
    exact (hj _ (by rw [hp]; exact hl) (by rw [hp]; exact hu)).flux_bound he
      (by rw [hp]; exact hr) h.symmetric
  · calc
      _ ≤ 4*Real.pi*R^2*(4374*ε^2/R) := by gcongr
      _ = _ := by field_simp; ring

end FieldShell

end JSPPenrose.BrayHalf.Shell
