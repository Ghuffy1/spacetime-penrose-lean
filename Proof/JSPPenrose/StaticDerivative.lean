import JSPPenrose.RadialTerms
import JSPPenrose.RepairHessian
import JSPPenrose.StaticSlice

/-! The inverse matrix and first derivatives of the static isotropic metric. -/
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

variable {n : E}


def staticSize (m r : ℝ) := (1 + potentialAt m r)^4

def staticRate (m r : ℝ) := -m/(r*(r+m/2))

theorem staticSize_pos (hm : 0 < m) (hr : 0 < r) : 0 < staticSize m r := by
  unfold staticSize potentialAt
  positivity

theorem staticSize_deriv (hm : 0 < m) (hr : 0 < r) :
    HasDerivAt (staticSize m) (2 * staticSize m r * staticRate m r) r := by
  have he := ((hasDerivAt_const r 1).add (potential_deriv m hr)).pow 4
  convert he using 1
  · rfl
  norm_num [staticSize,staticRate,potentialAt]
  field_simp
  ring

theorem static_inverse (hm : 0 < m) (hx : 0 < ‖x‖) :
    (staticMetric m x)⁻¹ = (staticSize m ‖x‖)⁻¹ • (1 : CovariantTensor) := by
  have hp := staticSize_pos hm hx
  let : Invertible (staticSize m ‖x‖) := invertibleOfNonzero hp.ne'
  change (staticSize m ‖x‖ • (1:CovariantTensor))⁻¹ = _
  rw [Matrix.inv_smul _ _ (by simp),invOf_eq_inv]
  simp

theorem static_entry_deriv (hm : 0 < m) (hx : 0 < ‖x‖) (a i j : I) :
    ∂ₑ a (fun z => staticMetric m z i j) x =
      2 * staticSize m ‖x‖ * staticRate m ‖x‖ * radialUnit x a * (1:CovariantTensor) i j := by
  have ht := staticSize_deriv hm hx
  have hd : DifferentiableAt ℝ (fun z : E => staticSize m ‖z‖) x :=
    ht.differentiableAt.comp x (radius_diff hx).differentiableAt
  change ∂ₑ a (fun z => staticSize m ‖z‖ * (1:CovariantTensor) i j) x = _
  rw [partialDerivative_mul hd (differentiableAt_const _) a,part_radial hx ht,
    partialDerivative_const,mul_zero,add_zero]

end JSPPenrose.RestCorrection
