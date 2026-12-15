module

public import JSPPenrose.WarpedGraphMomentum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Trace and norm contractions of the actual variable-lapse graph form.
Only the positive graph denominator is divided by. The scalar curvature
and the ambient Gauss equation remain separate identities.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace JSPPenrose.WarpedGraph

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

def gaussForm (base : TensorField) (lapse function : SpatialPoint → ℝ) : TensorField :=
  fun point => (weight base lapse function point)⁻¹ •
    (unnormalizedTensor base lapse function point +
      (lapse point ^ 2 * gradientPairing base lapse function point) •
        Matrix.vecMulVec (fun index => partialDerivative index function point)
          (fun index => partialDerivative index function point))

private theorem trace_contraction (inverse tensor : CovariantTensor)
    (hsymmetric : tensor.IsSymm) :
    (∑ row, ∑ column, inverse row column * tensor row column) =
      Matrix.trace (inverse * tensor) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro column _
  rw [hsymmetric.apply row column]

private theorem norm_contraction (inverse tensor : CovariantTensor)
    (hinverse : inverse.IsSymm) (htensor : tensor.IsSymm) :
    (∑ first, ∑ second, ∑ third, ∑ fourth,
      inverse first third * inverse second fourth * tensor first second * tensor third fourth) =
        Matrix.trace ((inverse * tensor) * (inverse * tensor)) := by
  symm
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro first _
  calc
    _ = ∑ third, ∑ middle, ∑ second,
        (inverse first third * tensor third middle) *
          (inverse middle second * tensor second first) := by
      conv_lhs =>
        arg 2
        ext
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    _ = ∑ third, ∑ second, ∑ middle,
        (inverse first third * tensor third middle) *
          (inverse middle second * tensor second first) := by
      apply Finset.sum_congr rfl
      intro third _
      exact Finset.sum_comm
    _ = ∑ second, ∑ third, ∑ middle,
        (inverse first third * tensor third middle) *
          (inverse middle second * tensor second first) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro second _
      apply Finset.sum_congr rfl
      intro third _
      apply Finset.sum_congr rfl
      intro fourth _
      rw [hinverse.apply second fourth, htensor.apply first second]
      ring

private theorem trace_rankOne_square (matrix : CovariantTensor)
    (first second : SpatialIndex → ℝ) :
    Matrix.trace ((matrix + Matrix.vecMulVec first second) *
      (matrix + Matrix.vecMulVec first second)) =
        Matrix.trace (matrix * matrix) + 2 * (second ⬝ᵥ (matrix *ᵥ first)) +
          (second ⬝ᵥ first) ^ 2 := by
  have hcross : Matrix.trace (matrix * Matrix.vecMulVec first second) =
      second ⬝ᵥ (matrix *ᵥ first) := by
    rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  have hreverse : Matrix.trace (Matrix.vecMulVec first second * matrix) =
      second ⬝ᵥ (matrix *ᵥ first) := by
    rw [Matrix.trace_mul_comm]
    exact hcross
  have hsquare : Matrix.trace (Matrix.vecMulVec first second * Matrix.vecMulVec first second) =
      (second ⬝ᵥ first) ^ 2 := by
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul,
      dotProduct_comm first second]
    change (second ⬝ᵥ first) * (second ⬝ᵥ first) = (second ⬝ᵥ first) ^ 2
    ring
  simp only [add_mul, mul_add, Matrix.trace_add, hcross, hreverse, hsquare]
  ring

private theorem rankOne_shape_defect
    (inverse tensor : CovariantTensor) (covector : SpatialIndex → ℝ)
    (coefficient correction : ℝ) (hinverse : inverse.IsSymm) (htensor : tensor.IsSymm) :
    let raised := inverse *ᵥ covector
    let image := tensor *ᵥ raised
    let changedInverse := inverse - coefficient • Matrix.vecMulVec raised raised
    let changedTensor := tensor + correction • Matrix.vecMulVec covector covector
    (Matrix.trace (changedInverse * changedTensor)) ^ 2 -
        Matrix.trace ((changedInverse * changedTensor) * (changedInverse * changedTensor)) =
      (Matrix.trace (inverse * tensor)) ^ 2 - Matrix.trace ((inverse * tensor) * (inverse * tensor)) +
        2 * ((correction * (1 - coefficient * (covector ⬝ᵥ raised)) *
                (covector ⬝ᵥ raised) - coefficient * (raised ⬝ᵥ image)) *
              Matrix.trace (inverse * tensor) -
            correction * (1 - coefficient * (covector ⬝ᵥ raised)) * (raised ⬝ᵥ image) +
            coefficient * (image ⬝ᵥ (inverse *ᵥ image))) := by
  dsimp only
  let raised := inverse *ᵥ covector
  let image := tensor *ᵥ raised
  let rankCovector := (correction * (1 - coefficient * (covector ⬝ᵥ raised))) • covector -
    coefficient • image
  have hright : raised ᵥ* tensor = image := by
    change raised ᵥ* tensor = tensor *ᵥ raised
    simpa only [htensor.eq] using Matrix.vecMul_transpose tensor raised
  have hcross : Matrix.vecMulVec raised raised * Matrix.vecMulVec covector covector =
      (covector ⬝ᵥ raised) • Matrix.vecMulVec raised covector := by
    rw [Matrix.vecMulVec_mul_vecMulVec, dotProduct_comm raised covector, Matrix.vecMulVec_smul]
  have hlinear :
      (inverse - coefficient • Matrix.vecMulVec raised raised) *
          (tensor + correction • Matrix.vecMulVec covector covector) =
        inverse * tensor + Matrix.vecMulVec raised rankCovector := by
    rw [sub_mul, mul_add, mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hright,
      Matrix.smul_mul, hcross]
    ext row column
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      rankCovector, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, raised]
    ring
  have hleft : covector ᵥ* inverse = raised := by
    change covector ᵥ* inverse = inverse *ᵥ covector
    simpa only [hinverse.eq] using Matrix.vecMul_transpose inverse covector
  have hscalar : covector ⬝ᵥ ((inverse * tensor) *ᵥ raised) = raised ⬝ᵥ image := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hleft]
  have himage : image ⬝ᵥ ((inverse * tensor) *ᵥ raised) = image ⬝ᵥ (inverse *ᵥ image) := by
    rw [← Matrix.mulVec_mulVec]
  rw [hlinear, trace_rankOne_square, Matrix.trace_add, Matrix.trace_vecMulVec]
  simp only [rankCovector, sub_dotProduct, smul_dotProduct, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm image raised, dotProduct_comm raised covector, hscalar, himage]
  ring

private theorem unnormalizedTensor_symmetric
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hfunction : ContDiffAt ℝ 2 function point) :
    (unnormalizedTensor base lapse function point).IsSymm := by
  apply Matrix.IsSymm.ext
  intro row column
  have h := auxiliaryTensor_symmetric base lapse function hsymmetric hfunction column row
  rw [auxiliaryTensor_eq_normalized_unnormalizedTensor base lapse function] at h
  change -(weight base lapse function point)⁻¹ *
      unnormalizedTensor base lapse function point column row =
    -(weight base lapse function point)⁻¹ *
      unnormalizedTensor base lapse function point row column at h
  exact mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero (weight_pos base lapse function hpositive).ne')) h

theorem gaussForm_traceNorm_difference
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hfunction : ContDiffAt ℝ 2 function point) :
    (tensorTrace (metric base lapse function) (gaussForm base lapse function) point) ^ 2 -
        tensorNormSq (metric base lapse function) (gaussForm base lapse function) point =
      ((tensorTrace base (unnormalizedTensor base lapse function) point) ^ 2 -
          tensorNormSq base (unnormalizedTensor base lapse function) point) /
        denominator base lapse function point +
      (2 * lapse point ^ 2 / (denominator base lapse function point) ^ 2) *
        (((unnormalizedTensor base lapse function point *ᵥ coordinateGradient base function point) ⬝ᵥ
              ((base point)⁻¹ *ᵥ
                (unnormalizedTensor base lapse function point *ᵥ coordinateGradient base function point))) -
          (tensorTrace base (unnormalizedTensor base lapse function) point +
            gradientPairing base lapse function point) *
              (coordinateGradient base function point ⬝ᵥ
                (unnormalizedTensor base lapse function point *ᵥ coordinateGradient base function point)) +
          tensorTrace base (unnormalizedTensor base lapse function) point *
            gradientPairing base lapse function point * gradientPairing base function function point) := by
  let inverse := (base point)⁻¹
  let covector : SpatialIndex → ℝ := fun index => partialDerivative index function point
  let raised := coordinateGradient base function point
  let tensor := unnormalizedTensor base lapse function point
  let image := tensor *ᵥ raised
  let scale := lapse point ^ 2
  let pairing := gradientPairing base lapse function point
  let denominator := denominator base lapse function point
  let unscaled := tensor + (scale * pairing) • Matrix.vecMulVec covector covector
  let changedInverse := inverse - (scale / denominator) • Matrix.vecMulVec raised raised
  have hraised : inverse *ᵥ covector = raised := rfl
  have hinverse := hpositive.inv.isHermitian.isSymm
  have htensor := unnormalizedTensor_symmetric base lapse function hpositive hsymmetric hfunction
  have hrank := rankOne_shape_defect inverse tensor covector (scale / denominator) (scale * pairing)
    hinverse htensor
  dsimp only at hrank
  simp only [hraised] at hrank
  have hdenominator : denominator = 1 + scale * (covector ⬝ᵥ raised) := rfl
  have hnonzero : denominator ≠ 0 := (denominator_pos base lapse function hpositive).ne'
  have hratio : 1 - scale / denominator * (covector ⬝ᵥ raised) = 1 / denominator := by
    have hnonzero' : 1 + scale * (covector ⬝ᵥ raised) ≠ 0 := hdenominator ▸ hnonzero
    rw [hdenominator]
    field_simp [hnonzero']
    ring
  have hweight : (weight base lapse function point) ^ 2 = denominator :=
    Real.sq_sqrt (denominator_pos base lapse function hpositive).le
  have hunscaledSymmetric : unscaled.IsSymm := by
    apply Matrix.IsSymm.ext
    intro row column
    simp only [unscaled, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [show tensor column row = tensor row column from htensor.apply row column]
    ring
  have hchangedSymmetric : changedInverse.IsSymm := by
    apply Matrix.IsSymm.ext
    intro row column
    simp only [changedInverse, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [show inverse column row = inverse row column from hinverse.apply row column]
    ring
  have htrace : tensorTrace (metric base lapse function) (gaussForm base lapse function) point =
      (weight base lapse function point)⁻¹ * Matrix.trace (changedInverse * unscaled) := by
    rw [tensorTrace, metric_inverse base lapse function hpositive]
    change (∑ row, ∑ column, changedInverse row column *
      ((weight base lapse function point)⁻¹ * unscaled row column)) = _
    rw [← trace_contraction changedInverse unscaled hunscaledSymmetric]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro column _
    ring
  have hnorm : tensorNormSq (metric base lapse function) (gaussForm base lapse function) point =
      ((weight base lapse function point)⁻¹) ^ 2 *
        Matrix.trace ((changedInverse * unscaled) * (changedInverse * unscaled)) := by
    rw [tensorNormSq, metric_inverse base lapse function hpositive]
    change (∑ first, ∑ second, ∑ third, ∑ fourth,
      changedInverse first third * changedInverse second fourth *
        ((weight base lapse function point)⁻¹ * unscaled first second) *
        ((weight base lapse function point)⁻¹ * unscaled third fourth)) = _
    rw [← norm_contraction changedInverse unscaled hchangedSymmetric hunscaledSymmetric]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    apply Finset.sum_congr rfl
    intro third _
    apply Finset.sum_congr rfl
    intro fourth _
    ring
  have hbaseTrace : tensorTrace base (unnormalizedTensor base lapse function) point =
      Matrix.trace (inverse * tensor) := trace_contraction inverse tensor htensor
  have hbaseNorm : tensorNormSq base (unnormalizedTensor base lapse function) point =
      Matrix.trace ((inverse * tensor) * (inverse * tensor)) :=
    norm_contraction inverse tensor hinverse htensor
  rw [htrace, hnorm, hbaseTrace, hbaseNorm]
  change ((weight base lapse function point)⁻¹ * Matrix.trace (changedInverse * unscaled)) ^ 2 -
      ((weight base lapse function point)⁻¹) ^ 2 *
        Matrix.trace ((changedInverse * unscaled) * (changedInverse * unscaled)) =
    (Matrix.trace (inverse * tensor) ^ 2 - Matrix.trace ((inverse * tensor) * (inverse * tensor))) /
      denominator + (2 * scale / denominator ^ 2) *
        (image ⬝ᵥ (inverse *ᵥ image) - (Matrix.trace (inverse * tensor) + pairing) *
          (raised ⬝ᵥ image) + Matrix.trace (inverse * tensor) * pairing * (covector ⬝ᵥ raised))
  calc
    _ = ((weight base lapse function point)⁻¹) ^ 2 *
        (Matrix.trace (changedInverse * unscaled) ^ 2 -
          Matrix.trace ((changedInverse * unscaled) * (changedInverse * unscaled))) := by ring
    _ = _ := by
      change ((weight base lapse function point)⁻¹) ^ 2 *
        (Matrix.trace ((inverse - (scale / denominator) • Matrix.vecMulVec raised raised) *
          (tensor + (scale * pairing) • Matrix.vecMulVec covector covector)) ^ 2 -
          Matrix.trace (((inverse - (scale / denominator) • Matrix.vecMulVec raised raised) *
            (tensor + (scale * pairing) • Matrix.vecMulVec covector covector)) *
            ((inverse - (scale / denominator) • Matrix.vecMulVec raised raised) *
            (tensor + (scale * pairing) • Matrix.vecMulVec covector covector)))) = _
      rw [hrank, hratio, inv_pow, hweight]
      field_simp [hnonzero]
      ring

private theorem hessian_symmetric
    (base : TensorField) (function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hfunction : ContDiffAt ℝ 2 function point) (row column : SpatialIndex) :
    coordinateHessian base function point row column =
      coordinateHessian base function point column row := by
  have h := unnormalizedTensor_symmetric base (fun _ => 1) function hpositive hsymmetric hfunction
  have heq := h.apply column row
  simpa only [unnormalizedTensor, symmetricDifferentials, partialDerivative_const,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul, zero_mul, mul_zero,
    add_zero] using heq

private theorem selfPairing_derivative
    (base : TensorField) (function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (hbase : ContDiffAt ℝ 1 base point)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hfunction : ContDiffAt ℝ 2 function point) (direction : SpatialIndex) :
    partialDerivative direction (gradientPairing base function function) point =
      2 * ∑ row, coordinateHessian base function point direction row *
        coordinateGradient base function point row := by
  have hgradient := contDiffAt_coordinateGradient_order 1 hbase hfunction hpositive.det_pos.ne'
  have hpair : DifferentiableAt ℝ (gradientPairing base function function) point := by
    unfold gradientPairing
    apply DifferentiableAt.fun_sum
    intro row _
    exact (((hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := spatialDirection row))).mul
        (contDiffAt_pi.mp hgradient row)).differentiableAt one_ne_zero
  have htrace : tensorTrace base (symmetricDifferentials function function) =
      fun other => 2 * gradientPairing base function function other := by
    funext other
    apply tensorTrace_symmetricDifferentials base function function
    apply Matrix.IsSymm.ext
    intro row column
    exact congrFun (hsymmetric column row) other
  have htraceDerivative : partialDerivative direction
      (tensorTrace base (symmetricDifferentials function function)) point =
        2 * partialDerivative direction (gradientPairing base function function) point := by
    rw [htrace, partialDerivative_mul (differentiableAt_const _) hpair,
      partialDerivative_const, zero_mul, zero_add]
  have hdiv := tensorDivergence_symmetricDifferentials base function function
    hpositive hfunction hfunction direction
  have hmomentum := momentumDensity_symmetricDifferentials base function function
    hbase hpositive hsymmetric hfunction hfunction direction
  unfold momentumDensity at hmomentum
  rw [hdiv, htraceDerivative] at hmomentum
  have hcontract : (∑ row, coordinateGradient base function point row *
      coordinateHessian base function point row direction) =
        ∑ row, coordinateHessian base function point direction row *
          coordinateGradient base function point row := by
    apply Finset.sum_congr rfl
    intro row _
    rw [hessian_symmetric base function hpositive hsymmetric hfunction row direction]
    ring
  simp only [hcontract] at hmomentum
  nlinarith only [hmomentum]

theorem weight_mul_coordinateGradient
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (hbase : ContDiffAt ℝ 1 base point)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hlapse : ContDiffAt ℝ 1 lapse point) (hfunction : ContDiffAt ℝ 2 function point)
    (output : SpatialIndex) :
    weight base lapse function point * coordinateGradient base (weight base lapse function) point output =
      lapse point * (((base point)⁻¹ *ᵥ
          (unnormalizedTensor base lapse function point *ᵥ coordinateGradient base function point)) output -
        gradientPairing base lapse function point * coordinateGradient base function point output) := by
  have hgradient := contDiffAt_coordinateGradient_order 1 hbase hfunction hpositive.det_pos.ne'
  have hpartial (index : SpatialIndex) : ContDiffAt ℝ 1 (partialDerivative index function) point :=
    (hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hpair : DifferentiableAt ℝ (gradientPairing base function function) point := by
    unfold gradientPairing
    apply DifferentiableAt.fun_sum
    intro index _
    exact ((hpartial index).mul (contDiffAt_pi.mp hgradient index)).differentiableAt one_ne_zero
  have hdenominator := denominator_contDiffAt_order 1 base lapse function hpositive hbase hlapse hfunction
  have hweightPositive := weight_pos base lapse function hpositive
  have hpointwise (index : SpatialIndex) :
      weight base lapse function point * partialDerivative index (weight base lapse function) point =
        lapse point * ((unnormalizedTensor base lapse function point *ᵥ
          coordinateGradient base function point) index -
          gradientPairing base lapse function point * partialDerivative index function point) := by
    have hD : partialDerivative index (denominator base lapse function) point =
        2 * lapse point * partialDerivative index lapse point *
          gradientPairing base function function point +
        lapse point ^ 2 * (2 * ∑ row, coordinateHessian base function point index row *
          coordinateGradient base function point row) := by
      have hsquare : partialDerivative index (fun other => lapse other ^ 2) point =
          2 * lapse point * partialDerivative index lapse point := by
        have hsame : (fun other => lapse other ^ 2) = fun other => lapse other * lapse other := by
          funext other
          ring
        rw [hsame, partialDerivative_mul (hlapse.differentiableAt one_ne_zero)
          (hlapse.differentiableAt one_ne_zero)]
        ring
      change partialDerivative index (fun other => 1 + lapse other ^ 2 *
        gradientPairing base function function other) point = _
      have hadd := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ =>
        derivative (spatialDirection index))
          (fderiv_const_add (1 : ℝ) (𝕜 := ℝ) (x := point)
            (f := fun other => lapse other ^ 2 * gradientPairing base function function other))
      change partialDerivative index (fun other => 1 + lapse other ^ 2 *
          gradientPairing base function function other) point =
        partialDerivative index (fun other => lapse other ^ 2 *
          gradientPairing base function function other) point at hadd
      have hsq : DifferentiableAt ℝ (fun y => lapse y ^ 2) point := (hlapse.differentiableAt one_ne_zero).pow 2
      rw [hadd, partialDerivative_mul hsq hpair,
        hsquare, selfPairing_derivative base function hpositive hbase hsymmetric hfunction]
    have hsqrt := ((hdenominator.differentiableAt one_ne_zero).hasFDerivAt).sqrt
      (denominator_pos base lapse function hpositive).ne'
    have hvalue := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ =>
      derivative (spatialDirection index)) hsqrt.fderiv
    change partialDerivative index (weight base lapse function) point =
      (1 / (2 * weight base lapse function point)) *
        partialDerivative index (denominator base lapse function) point at hvalue
    have hmult : weight base lapse function point *
        partialDerivative index (weight base lapse function) point =
          partialDerivative index (denominator base lapse function) point / 2 := by
      rw [hvalue]
      field_simp [hweightPositive.ne']
    rw [hmult, hD]
    have hN : (unnormalizedTensor base lapse function point *ᵥ
        coordinateGradient base function point) index =
      lapse point * (∑ row, coordinateHessian base function point index row *
        coordinateGradient base function point row) +
      partialDerivative index lapse point * gradientPairing base function function point +
      partialDerivative index function point * gradientPairing base lapse function point := by
      change (∑ row, (lapse point * coordinateHessian base function point index row +
          (partialDerivative index lapse point * partialDerivative row function point +
            partialDerivative index function point * partialDerivative row lapse point)) *
            coordinateGradient base function point row) = _
      calc
        _ = ∑ row, ((lapse point * (coordinateHessian base function point index row *
              coordinateGradient base function point row) +
            partialDerivative index lapse point * (partialDerivative row function point *
              coordinateGradient base function point row)) +
            partialDerivative index function point * (partialDerivative row lapse point *
              coordinateGradient base function point row)) := by
          apply Finset.sum_congr rfl
          intro row _
          ring
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum, gradientPairing]
    rw [hN]
    ring
  change weight base lapse function point *
      (∑ index, (base point)⁻¹ output index *
        partialDerivative index (weight base lapse function) point) =
    lapse point * ((∑ index, (base point)⁻¹ output index *
      (unnormalizedTensor base lapse function point *ᵥ coordinateGradient base function point) index) -
      gradientPairing base lapse function point * coordinateGradient base function point output)
  rw [Finset.mul_sum]
  calc
    _ = ∑ index, (lapse point * ((base point)⁻¹ output index *
        (unnormalizedTensor base lapse function point *ᵥ coordinateGradient base function point) index) -
        (lapse point * gradientPairing base lapse function point) *
          ((base point)⁻¹ output index * partialDerivative index function point)) := by
      apply Finset.sum_congr rfl
      intro index _
      rw [mul_left_comm, hpointwise]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change _ - _ * coordinateGradient base function point output = _
      ring

end

end JSPPenrose.WarpedGraph
