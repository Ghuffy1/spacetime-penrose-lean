import JSPPenrose.BrayHalfCylinderSuper
import JSPPenrose.RadialUnit
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold.Cylindrical
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
open SmoothPositivePartApproximation

variable {r t s : ℝ}


open RestCorrection
variable {x : SpatialPoint} {v : ℝ → ℝ} {G : TensorField}

theorem second_partial (hv : ContDiff ℝ ∞ v) (hx : 0 < ‖x‖) (i : SpatialIndex) :
    partialDerivative i (partialDerivative i (fun z => v ‖z‖)) x =
      deriv (deriv v) ‖x‖ * radialUnit x i ^ 2 +
        deriv v ‖x‖ * ((1 - radialUnit x i ^ 2) / ‖x‖) := by
  have hi := hv.differentiable (by simp)
  have hh := (contDiff_infty_iff_deriv.mp hv).2.differentiable (by simp)
  have he : partialDerivative i (fun z => v ‖z‖) =ᶠ[𝓝 x]
      fun z : SpatialPoint => deriv v ‖z‖ * radialUnit z i :=
    (continuous_norm.continuousAt.eventually_const_lt hx).mono fun y hy =>
      part_radial hy (hi _).hasDerivAt i
  have hd : DifferentiableAt ℝ (fun z : SpatialPoint => deriv v ‖z‖) x :=
    (hh _).comp x (radius_diff hx).differentiableAt
  rw [partialDerivative_congr he,partialDerivative_mul hd (radialUnit_diff hx i),
    part_radial hx (hh _).hasDerivAt,part_radialUnit hx,Matrix.one_apply_eq]
  ring

theorem flat_christoffel (x : SpatialPoint) (i j k : SpatialIndex) :
    coordinateChristoffel (fun _ => 1) x i j k = 0 := by
  simp [coordinateChristoffel,partialDerivative]

theorem flat_scalar (hx : G =ᶠ[𝓝 x] (fun _ => 1)) :
    coordinateScalarCurvature G x = 0 := by
  rw [coordinateScalarCurvature_congr hx]
  simp [coordinateScalarCurvature,coordinateRicci,partialDerivative]

theorem flat_laplacian (hx : G =ᶠ[𝓝 x] (fun _ => 1)) (g : SpatialPoint → ℝ) :
    coordinateLaplacian G g x = ∑ i, partialDerivative i (partialDerivative i g) x := by
  simp [coordinateLaplacian,JSPPenrose.tensorTrace,JSPPenrose.coordinateHessian,
    coordinateChristoffel_congr hx,hx.self_of_nhds,Matrix.one_apply]

theorem radial_diag (hv : ContDiff ℝ ∞ v) (hx : 0 < ‖x‖) (hg : G =ᶠ[𝓝 x] (fun _ => 1)) :
    coordinateLaplacian G (fun z => v ‖z‖) x = radialLap v ‖x‖ := by
  have hs : ∑ i, radialUnit x i ^ 2 = 1 := by
    have hh := EuclideanSpace.norm_sq_eq (radialUnit x)
    simpa only [radialUnit_norm hx,one_pow,Real.norm_eq_abs,sq_abs] using hh.symm
  rw [flat_laplacian hg]
  simp only [second_partial hv hx,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_div,Finset.sum_sub_distrib,hs,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,radialLap]
  ring

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold.Cylindrical
