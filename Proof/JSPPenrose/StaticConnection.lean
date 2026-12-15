import JSPPenrose.StaticDerivative

/-! The trace of the Christoffel symbols and the contraction with the radial direction on the static end. -/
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


theorem sum_delta (f : I → ℝ) (i : I) :
    (∑ l, (1:CovariantTensor) i l * f l) = f i := by simp [Matrix.one_apply]

theorem sum_diagonal (f : I → I → ℝ) :
    (∑ i, ∑ j, (1:CovariantTensor) i j * f i j) = ∑ i, f i i := by simp [Matrix.one_apply]

theorem static_christoffel (hm : 0 < m) (hx : 0 < ‖x‖) (a i : I) :
    coordinateChristoffel (staticMetric m) x a i i =
      staticRate m ‖x‖ * (2 * radialUnit x i * (1:CovariantTensor) a i - radialUnit x a) := by
  have hp := staticSize_pos hm hx
  simp only [coordinateChristoffel,static_inverse hm hx,Matrix.smul_apply,smul_eq_mul,
    static_entry_deriv hm hx,Matrix.one_apply_eq,mul_one,mul_assoc,← Finset.mul_sum,sum_delta]
  rw [show (1:CovariantTensor) i a = (1:CovariantTensor) a i by simp [Matrix.one_apply,eq_comm]]
  field_simp
  ring

theorem static_trace (hm : 0 < m) (hx : 0 < ‖x‖) (a : I) :
    (∑ i, coordinateChristoffel (staticMetric m) x a i i) =
      -staticRate m ‖x‖ * radialUnit x a := by
  simp only [static_christoffel hm hx,← Finset.mul_sum,Finset.sum_sub_distrib]
  simp [SpatialIndex,Matrix.one_apply]
  ring

theorem static_radial_connection (hm : 0 < m) (hx : 0 < ‖x‖) (R : ℝ) :
    (∑ i, ∑ a, connectionOf (firstData R (staticMetric m) zeroTensorField x) a i i *
      radialUnit x a) = -(R*staticRate m ‖x‖) := by
  rw [Finset.sum_comm]
  simp only [connectionOf_scaled,← Finset.sum_mul,← Finset.mul_sum,static_trace hm hx]
  have hn := norm_components (radialUnit x)
  rw [radialUnit_norm hx,one_pow] at hn
  calc
    _ = -(R*staticRate m ‖x‖) * ∑ a, radialUnit x a * radialUnit x a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [← hn,mul_one]

end JSPPenrose.RestCorrection
