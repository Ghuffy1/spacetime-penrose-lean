import JSPPenrose.RadialTerms
import JSPPenrose.RepairHessian

/-! The coordinate Hessian and Laplacian of the radial repair in normalized variables. -/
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


theorem repair_connection (g k : TensorField) (B C R ε : ℝ) (hx : 0 < ‖x‖) (i j : I) :
    (∑ a, coordinateChristoffel g x a i j * ∂ₑ a (repairFactor B C R ε) x) =
      -(ε/R^3) * repairSpeed B C (‖x‖/R) *
        (∑ a, connectionOf (firstData R g k x) a i j * radialUnit x a) := by
  by_cases hr : R = 0
  · simp [hr,repair_part _ _ _ _ hx,repairSlope]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [connectionOf_scaled,repair_part _ _ _ _ hx,repairSlope]
  field_simp

theorem repair_coordinateHessian (g k : TensorField) (B C ε : ℝ)
    (hR : 0 < R) (hx : 0 < ‖x‖) (i j : I) :
    coordinateHessian g (repairFactor B C R ε) x i j =
      -(ε/R^3) * (deriv (repairSpeed B C) (‖x‖/R) * radialUnit x i * radialUnit x j +
        repairSpeed B C (‖x‖/R) * (radialProject (radialUnit x) i j / (‖x‖/R) -
          ∑ a, connectionOf (firstData R g k x) a i j * radialUnit x a)) := by
  rw [coordinateHessian,repair_connection g k _ _ _ _ hx,repair_second _ _ _ _ hx,repairSlope]
  field_simp
  ring

theorem repair_laplacian (g k : TensorField) (B C ε : ℝ) (hR : 0 < R) (hx : 0 < ‖x‖) :
    coordinateLaplacian g (repairFactor B C R ε) x =
      -(ε/R^3) * (deriv (repairSpeed B C) (‖x‖/R) * radialWeight (firstData R g k x) (radialUnit x) +
        repairSpeed B C (‖x‖/R) * radialDrift (firstData R g k x) (radialUnit x) (‖x‖/R)) := by
  simp only [coordinateLaplacian,tensorTrace,repair_coordinateHessian g k B C ε hR hx,radialWeight,
    normForm,radialDrift,radialProject,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [firstData]
  ring

end JSPPenrose.RestCorrection
