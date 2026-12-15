import JSPPenrose.BrayHalfScaledMetric

/-! Exact covariance of the homogeneous scalar equation under dilations. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Diffuse.Capacity
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Matrix.Norms.Elementwise
open CompactFlatHessian
variable {G A : TensorField} {L : SpatialPoint → SpatialPoint}
  {u : SpatialPoint → ℝ} {x z : SpatialPoint} {B R q r : ℝ}

theorem partial_zoom (u : SpatialPoint → ℝ) (z : SpatialPoint) (hr : 0 < r)
    (x : SpatialPoint) (i : SpatialIndex) :
    partialDerivative i (fun y => u (z + r • y)) x = r * partialDerivative i u (z + r • x) := by
  have h := congrArg (fun d => d ![spatialDirection i])
    (iteratedFDeriv_affine_rescale u z r hr 1 x)
  simpa only [iteratedFDeriv_one_apply,Matrix.cons_val_zero,smul_apply,
    smul_eq_mul,pow_one,partialDerivative] using h

theorem christoffel_zoom (G : TensorField) (z : SpatialPoint) (hr : 0 < r)
    (x : SpatialPoint) (i j k : SpatialIndex) :
    coordinateChristoffel (zoom G z r) x i j k =
      r * coordinateChristoffel G (z + r • x) i j k := by
  rw [coordinateChristoffel,coordinateChristoffel,← mul_div_assoc,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  unfold zoom
  rw [partial_zoom (fun y => G y l k) z hr,partial_zoom (fun y => G y j l) z hr,
    partial_zoom (fun y => G y j k) z hr]
  ring

theorem drift_zoom (G : TensorField) (z : SpatialPoint) (hr : 0 < r) (x : SpatialPoint) :
    coordinateLaplacianDrift (zoom G z r) x = r • coordinateLaplacianDrift G (z + r • x) := by
  rw [coordinateLaplacianDrift_eq_lift,coordinateLaplacianDrift_eq_lift,← map_smul]
  congr 1
  ext i
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,christoffel_zoom G z hr]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

def scalarZoom (q : ℝ) (u : SpatialPoint → ℝ) (z : SpatialPoint) (r : ℝ) (x : SpatialPoint) :=
  r^q * u (z + r • x)

theorem iterated_zoom (q : ℝ) (hr : 0 < r) {k : ℕ}
    (hu : ContDiffAt ℝ k u (z + r • x)) :
    iteratedFDeriv ℝ k (scalarZoom q u z r) x =
      (r^q * r^k) • iteratedFDeriv ℝ k u (z + r • x) := by
  have hc : ContDiffAt ℝ k (fun y => u (z + r • y)) x :=
    hu.comp x (contDiffAt_const.add (contDiffAt_id.const_smul r))
  change iteratedFDeriv ℝ k (fun y => r^q • u (z + r • y)) x = _
  rw [iteratedFDeriv_const_smul_apply' hc,iteratedFDeriv_affine_rescale u z r hr,smul_smul]

theorem first_zoom (q : ℝ) (hr : 0 < r) (hu : ContDiffAt ℝ 1 u (z + r • x)) :
    fderiv ℝ (scalarZoom q u z r) x = (r^q * r) • fderiv ℝ u (z + r • x) := by
  ext v
  have he := congrArg (fun d => d ![v]) (iterated_zoom q hr hu)
  simpa only [iteratedFDeriv_one_apply,Matrix.cons_val_zero,smul_apply,
    pow_one] using he

theorem trace_zoom (q : ℝ) (hr : 0 < r) (hu : ContDiffAt ℝ 2 u (z + r • x))
    (A : SpatialPoint →L[ℝ] SpatialPoint) :
    Elliptic.traceHessian A (scalarZoom q u z r) x =
      (r^q * r^2) * Elliptic.traceHessian A u (z + r • x) := by
  rw [Elliptic.traceHessian_eq_sum_iteratedFDeriv (EuclideanSpace.basisFun SpatialIndex ℝ),
    Elliptic.traceHessian_eq_sum_iteratedFDeriv (EuclideanSpace.basisFun SpatialIndex ℝ),
    iterated_zoom q hr (k:=2) hu]
  simp only [smul_apply,smul_eq_mul,Finset.mul_sum]

theorem equation_zoom (q : ℝ) (hr : 0 < r) (hu : ContDiffAt ℝ 2 u (z + r • x))
    (he : coordinateLaplacian G u (z + r • x) = 0) :
    Elliptic.nondivOperator (coordinatePrincipal (zoom G z r))
      (coordinateLaplacianDrift (zoom G z r)) (fun _ => 0) (scalarZoom q u z r) x = 0 := by
  have h := coordinateLaplacian_eq_ellipticOperator G (fun _ => 0) u _ hu
  simp only [sub_zero,map_zero,he,neg_zero,Elliptic.nondivOperator,zero_mul,add_zero] at h
  rw [Elliptic.nondivOperator,trace_zoom q hr hu,first_zoom q hr (hu.of_le (by norm_num)),
    drift_zoom G z hr,smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    zero_mul,add_zero]
  change -(r^q * r^2 * Elliptic.traceHessian (coordinatePrincipal G (z + r • x)) u (z + r • x)) +
    r^q * r * (r * fderiv ℝ u (z + r • x) (coordinateLaplacianDrift G (z + r • x))) = 0
  linear_combination r^q * r^2 * h

end JSPPenrose.BrayHalf.Diffuse.Capacity
