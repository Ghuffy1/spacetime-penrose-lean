module

public import JSPPenrose.WarpedGraphMomentumProduct
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
The divergence of the actual symmetric product of two scalar differentials.
The proof uses covariant gradients and retains finite scalar regularity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WarpedGraph

noncomputable section

open Filter Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def gradientPairing (base : TensorField) (first second : SpatialPoint → ℝ)
    (point : SpatialPoint) : ℝ :=
  ∑ index, partialDerivative index first point * coordinateGradient base second point index

def symmetricDifferentials (first second : SpatialPoint → ℝ) : TensorField :=
  fun point row column =>
    partialDerivative row first point * partialDerivative column second point +
      partialDerivative row second point * partialDerivative column first point

private theorem hessian_symmetric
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

private theorem gradient_derivative (base : TensorField) (scalar : SpatialPoint → ℝ)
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

private theorem gradient_pairing_derivative
    (base : TensorField) (first second : SpatialPoint → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (hpositive : (base point).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hfirst : ContDiffAt ℝ 2 first point) (hsecond : ContDiffAt ℝ 2 second point)
    (direction : SpatialIndex) :
    partialDerivative direction (gradientPairing base first second) point =
      (∑ index, coordinateHessian base first point direction index *
        coordinateGradient base second point index) +
      ∑ index, coordinateHessian base second point direction index *
        coordinateGradient base first point index := by
  have hfirstPartial (index : SpatialIndex) :
      DifferentiableAt ℝ (partialDerivative index first) point :=
    ((hfirst.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  have hsecondGradient := contDiffAt_coordinateGradient_order 1 hbase hsecond hpositive.det_pos.ne'
  have hgradient (index : SpatialIndex) :=
    (contDiffAt_pi.mp hsecondGradient index).differentiableAt one_ne_zero
  unfold gradientPairing
  rw [partialDerivative_sum
    (f := fun (index : SpatialIndex) (other : SpatialPoint) =>
      partialDerivative index first other * coordinateGradient base second other index)
    Finset.univ (fun index _ => by
      exact (hfirstPartial index).fun_mul (hgradient index)) direction]
  simp_rw [partialDerivative_mul (hfirstPartial _) (hgradient _)]
  have hfirstD (index : SpatialIndex) :
      partialDerivative direction (partialDerivative index first) point =
        coordinateHessian base first point direction index +
          ∑ output, coordinateChristoffel base point output direction index *
            partialDerivative output first point := by
    unfold coordinateHessian
    ring
  have hsecondD (index : SpatialIndex) :
      partialDerivative direction (fun other => coordinateGradient base second other index) point =
        (∑ output, (base point)⁻¹ index output * coordinateHessian base second point direction output) -
          ∑ output, coordinateChristoffel base point index direction output *
            coordinateGradient base second point output := by
    have h := gradient_derivative base second hbase hpositive hsymmetric hsecond direction index
    unfold vectorDerivative at h
    linarith only [h]
  simp_rw [hfirstD, hsecondD]
  have hcancel :
      (∑ index, ∑ output, coordinateChristoffel base point output direction index *
          partialDerivative output first point * coordinateGradient base second point index) =
        ∑ index, ∑ output, partialDerivative index first point *
          (coordinateChristoffel base point index direction output *
            coordinateGradient base second point output) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro index _
    apply Finset.sum_congr rfl
    intro output _
    ring
  have hinverse := hpositive.inv.isHermitian.isSymm
  have hraise :
      (∑ index, ∑ output, partialDerivative index first point *
        ((base point)⁻¹ index output * coordinateHessian base second point direction output)) =
      ∑ output, coordinateHessian base second point direction output *
        coordinateGradient base first point output := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro output _
    simp only [coordinateGradient, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro index _
    rw [hinverse.apply output index]
    ring
  simp only [add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  simp only [mul_assoc] at hcancel hraise
  rw [hcancel, hraise]
  ring

private theorem differentialProduct_covariantDerivative
    (base : TensorField) (first second : SpatialPoint → ℝ) {point : SpatialPoint}
    (hfirst : ContDiffAt ℝ 2 first point) (hsecond : ContDiffAt ℝ 2 second point)
    (direction row column : SpatialIndex) :
    partialDerivative direction (fun other =>
        partialDerivative row first other * partialDerivative column second other) point -
      (∑ output, coordinateChristoffel base point output direction row *
        (partialDerivative output first point * partialDerivative column second point)) -
      (∑ output, coordinateChristoffel base point output direction column *
        (partialDerivative row first point * partialDerivative output second point)) =
      coordinateHessian base first point direction row * partialDerivative column second point +
        partialDerivative row first point * coordinateHessian base second point direction column := by
  have hfirstD : DifferentiableAt ℝ (partialDerivative row first) point :=
    ((hfirst.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  have hsecondD : DifferentiableAt ℝ (partialDerivative column second) point :=
    ((hsecond.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  rw [partialDerivative_mul hfirstD hsecondD]
  simp only [coordinateHessian, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]
  ring

theorem tensorDivergence_differentialProduct
    (base : TensorField) (first second : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hfirst : ContDiffAt ℝ 2 first point) (hsecond : ContDiffAt ℝ 2 second point)
    (index : SpatialIndex) :
    tensorDivergence base (fun other row column =>
        partialDerivative row first other * partialDerivative column second other) point index =
      coordinateLaplacian base first point * partialDerivative index second point +
        ∑ row, coordinateGradient base first point row * coordinateHessian base second point row index := by
  unfold tensorDivergence
  simp_rw [differentialProduct_covariantDerivative base first second hfirst hsecond]
  simp only [mul_add, Finset.sum_add_distrib]
  apply congrArg₂ (fun first second : ℝ => first + second)
  · simp only [coordinateLaplacian, tensorTrace, Finset.sum_mul, mul_assoc]
  · simp only [coordinateGradient, Finset.sum_mul, mul_assoc]

theorem tensorDivergence_symmetricDifferentials
    (base : TensorField) (first second : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hfirst : ContDiffAt ℝ 2 first point) (hsecond : ContDiffAt ℝ 2 second point)
    (index : SpatialIndex) :
    tensorDivergence base (symmetricDifferentials first second) point index =
      coordinateLaplacian base first point * partialDerivative index second point +
        coordinateLaplacian base second point * partialDerivative index first point +
        (∑ row, coordinateGradient base first point row * coordinateHessian base second point row index) +
        ∑ row, coordinateGradient base second point row * coordinateHessian base first point row index := by
  have hfirstPartial (index : SpatialIndex) :=
    ((hfirst.fderiv_right (m := 1) (by norm_num)).clm_apply
      (show ContDiffAt ℝ 1 (fun _ : SpatialPoint => spatialDirection index) point from contDiffAt_const)).differentiableAt one_ne_zero
  have hsecondPartial (index : SpatialIndex) :=
    ((hsecond.fderiv_right (m := 1) (by norm_num)).clm_apply
      (show ContDiffAt ℝ 1 (fun _ : SpatialPoint => spatialDirection index) point from contDiffAt_const)).differentiableAt one_ne_zero
  have hsum (direction row column : SpatialIndex) :
      partialDerivative direction (fun other => symmetricDifferentials first second other row column) point =
        partialDerivative direction (fun other => partialDerivative row first other *
          partialDerivative column second other) point +
        partialDerivative direction (fun other => partialDerivative row second other *
          partialDerivative column first other) point := by
    exact congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection direction))
      (fderiv_fun_add ((hfirstPartial row).mul (hsecondPartial column))
        ((hsecondPartial row).mul (hfirstPartial column)))
  have hsplit : tensorDivergence base (symmetricDifferentials first second) point index =
      tensorDivergence base (fun other row column =>
        partialDerivative row first other * partialDerivative column second other) point index +
      tensorDivergence base (fun other row column =>
        partialDerivative row second other * partialDerivative column first other) point index := by
    unfold tensorDivergence
    simp_rw [hsum]
    simp only [symmetricDifferentials, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro direction _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro row _
    ring
  rw [hsplit, tensorDivergence_differentialProduct base first second hpositive hfirst hsecond,
    tensorDivergence_differentialProduct base second first hpositive hsecond hfirst]
  ring

theorem tensorTrace_symmetricDifferentials
    (base : TensorField) (first second : SpatialPoint → ℝ) {point : SpatialPoint}
    (hsymmetric : (base point).IsSymm) :
    tensorTrace base (symmetricDifferentials first second) point =
      2 * gradientPairing base first second point := by
  have hinverse := hsymmetric.inv
  have hswap : (∑ row, ∑ column, (base point)⁻¹ row column *
      (partialDerivative row second point * partialDerivative column first point)) =
      ∑ row, ∑ column, (base point)⁻¹ row column *
        (partialDerivative row first point * partialDerivative column second point) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro column _
    rw [hinverse.apply row column]
    ring
  simp only [tensorTrace, symmetricDifferentials, mul_add, Finset.sum_add_distrib]
  rw [hswap]
  simp only [gradientPairing, coordinateGradient, Finset.mul_sum]
  have hfirstSum : (∑ row, ∑ column, (base point)⁻¹ row column *
      (partialDerivative row first point * partialDerivative column second point)) =
      ∑ row, ∑ column, partialDerivative row first point *
        ((base point)⁻¹ row column * partialDerivative column second point) := by
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro column _
    ring
  rw [hfirstSum]
  rw [←two_mul]
  simp only [Finset.mul_sum, mul_assoc]

theorem momentumDensity_symmetricDifferentials
    (base : TensorField) (first second : SpatialPoint → ℝ) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (hpositive : (base point).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hfirst : ContDiffAt ℝ 2 first point) (hsecond : ContDiffAt ℝ 2 second point)
    (index : SpatialIndex) :
    momentumDensity base (symmetricDifferentials first second) point index =
      coordinateLaplacian base first point * partialDerivative index second point +
        coordinateLaplacian base second point * partialDerivative index first point -
        (∑ row, coordinateHessian base first point index row * coordinateGradient base second point row) -
        ∑ row, coordinateHessian base second point index row * coordinateGradient base first point row := by
  have hdet := hpositive.det_pos.ne'
  have htrace : tensorTrace base (symmetricDifferentials first second) =
      (fun other => 2 * gradientPairing base first second other) := by
    funext other
    apply tensorTrace_symmetricDifferentials base first second
    apply Matrix.IsSymm.ext
    intro row column
    exact congrFun (hsymmetric column row) other
  have hgradientSecond := contDiffAt_coordinateGradient_order 1 hbase hsecond hdet
  have hpairRegular : DifferentiableAt ℝ (gradientPairing base first second) point := by
    unfold gradientPairing
    apply DifferentiableAt.fun_sum
    intro row _
    exact (((hfirst.fderiv_right (m := 1) (by norm_num)).clm_apply
      (show ContDiffAt ℝ 1 (fun _ : SpatialPoint => spatialDirection row) point from contDiffAt_const)).mul
        (contDiffAt_pi.mp hgradientSecond row)).differentiableAt one_ne_zero
  have hderivative : partialDerivative index
      (tensorTrace base (symmetricDifferentials first second)) point =
      2 * partialDerivative index (gradientPairing base first second) point := by
    rw [htrace, partialDerivative_mul (differentiableAt_const _) hpairRegular,
      partialDerivative_const, zero_mul, zero_add]
  have hsymFirst (row : SpatialIndex) : coordinateHessian base first point row index =
      coordinateHessian base first point index row :=
    hessian_symmetric base first hsymmetric hfirst row index
  have hsymSecond (row : SpatialIndex) : coordinateHessian base second point row index =
      coordinateHessian base second point index row :=
    hessian_symmetric base second hsymmetric hsecond row index
  unfold momentumDensity
  rw [tensorDivergence_symmetricDifferentials base first second hpositive hfirst hsecond,
    hderivative, gradient_pairing_derivative base first second hbase hpositive hsymmetric hfirst hsecond]
  simp_rw [hsymFirst, hsymSecond]
  have hswapFirst : (∑ row, coordinateGradient base second point row * coordinateHessian base first point index row) =
      ∑ row, coordinateHessian base first point index row * coordinateGradient base second point row := by
    apply Finset.sum_congr rfl
    intro row _
    exact mul_comm _ _
  have hswapSecond : (∑ row, coordinateGradient base first point row * coordinateHessian base second point index row) =
      ∑ row, coordinateHessian base second point index row * coordinateGradient base first point row := by
    apply Finset.sum_congr rfl
    intro row _
    exact mul_comm _ _
  rw [hswapFirst, hswapSecond]
  ring

end

end JSPPenrose.WarpedGraph
