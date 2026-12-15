import JSPPenrose.WarpedGraphScalarIdentity

/-! Metric compatibility, Hessian symmetry and the derivative of the raised differential. These local calculations also occur in the graph product rules. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.CoordinateConformal
open Set Filter Matrix WarpedGraph
open scoped Topology ContDiff Matrix.Norms.Elementwise

def differential (u : SpatialPoint → ℝ) (x : SpatialPoint) : CartesianPoint :=
  fun a => partialDerivative a u x

theorem gradient_as_vector (g : TensorField) (u : SpatialPoint → ℝ) (x : SpatialPoint) :
    coordinateGradient g u x = (g x)⁻¹ *ᵥ differential u x := rfl

theorem christoffel_symm {g : TensorField}
    (hs : ∀ i j, (fun y => g y i j) = (fun y => g y j i))
    (x : SpatialPoint) (a i j : SpatialIndex) :
    coordinateChristoffel g x a i j = coordinateChristoffel g x a j i := by
  unfold coordinateChristoffel
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [hs b j,hs i b,hs i j]
  ring

theorem diff_differentiable {u : SpatialPoint → ℝ} {x : SpatialPoint}
    (hu : ContDiffAt ℝ 2 u x) (i : SpatialIndex) :
    DifferentiableAt ℝ (fun y => differential u y i) x :=
  (((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const) :
    ContDiffAt ℝ 1 (fun y => differential u y i) x).differentiableAt one_ne_zero

theorem component_differentiable {g : TensorField} {x : SpatialPoint}
    (hg : ContDiffAt ℝ 1 g x) (i j : SpatialIndex) :
    DifferentiableAt ℝ (fun y => g y i j) x :=
  (contDiffAt_pi.mp (contDiffAt_pi.mp hg i) j).differentiableAt one_ne_zero

theorem metric_compatibility
    (base : TensorField) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (direction first second : SpatialIndex) :
    partialDerivative direction (fun other => base other first second) point =
      (∑ output, coordinateChristoffel base point output direction first * base point output second) +
        ∑ output, coordinateChristoffel base point output direction second * base point first output := by
  have hfirst (index : SpatialIndex) : (tensorPartialDerivative index base point).IsSymm := by
    apply Matrix.IsSymm.ext
    intro row column
    exact congrArg (fun field : SpatialPoint → ℝ => partialDerivative index field point)
      (hsymmetric column row)
  have h := CollarCoordinates.metricChristoffelJet_compatibility (base point)
    (fun index => tensorPartialDerivative index base point) hpositive.isHermitian.isSymm
    hpositive.det_pos.ne' hfirst direction first second
  change partialDerivative direction (fun other => base other first second) point -
      (∑ output, coordinateChristoffel base point output direction first * base point output second) -
      (∑ output, coordinateChristoffel base point output direction second * base point first output) = 0 at h
  linarith only [h]

theorem hessian_symmetric
    (base : TensorField) (scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hscalar : ContDiffAt ℝ 2 scalar point) (first second : SpatialIndex) :
    coordinateHessian base scalar point first second =
      coordinateHessian base scalar point second first := by
  have hconnection (output : SpatialIndex) :
      coordinateChristoffel base point output first second =
        coordinateChristoffel base point output second first := by
    unfold coordinateChristoffel
    congr 1
    apply Finset.sum_congr rfl
    intro contracted _
    rw [hsymmetric contracted second, hsymmetric first contracted, hsymmetric first second]
    ring
  have hpartial : partialDerivative first (partialDerivative second scalar) point =
      partialDerivative second (partialDerivative first scalar) point := by
    rw [Elliptic.secondPartial_eq_fderiv_fderiv hscalar,
      Elliptic.secondPartial_eq_fderiv_fderiv hscalar]
    exact hscalar.isSymmSndFDerivAt (by norm_num) _ _
  simp only [coordinateHessian, hpartial, hconnection]

theorem gradient_derivative (base : TensorField) (scalar : SpatialPoint → ℝ)
    {point : SpatialPoint} (hbase : ContDiffAt ℝ 1 base point) (hpositive : (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (hscalar : ContDiffAt ℝ 2 scalar point) (direction output : SpatialIndex) :
    vectorDerivative base (coordinateGradient base scalar) point direction output =
      ∑ index, (base point)⁻¹ output index * coordinateHessian base scalar point direction index := by
  have h := raised_shift_derivative base (fun _ => (1 : ℝ)) scalar hbase hpositive hsymmetric
    contDiffAt_const hscalar direction output
  have unitShift : shiftVector base (fun _ => (1 : ℝ)) scalar = coordinateGradient base scalar := by
    funext p
    simp only [shiftVector, one_pow, one_smul]
  simpa only [unitShift, Pi.one_apply, one_pow, one_smul, shiftCovector, one_mul,
    covectorDerivative, coordinateHessian] using h

end JSPPenrose.CoordinateConformal
