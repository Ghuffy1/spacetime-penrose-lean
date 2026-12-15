module

public import JSPPenrose.WarpedGraphGradientProduct
public import JSPPenrose.WarpedGraphRegularity
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.Ring

/-!
The momentum of the unnormalized warped graph tensor is obtained from
actual scalar and differential-tensor product rules. Its only remaining
curvature term is the momentum of the original coordinate Hessian.
-/

@[expose] public section

namespace JSPPenrose.WarpedGraph

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

def unnormalizedTensor (base : TensorField) (lapse function : SpatialPoint → ℝ) : TensorField :=
  fun point => lapse point • coordinateHessian base function point +
    symmetricDifferentials lapse function point

private theorem hessian_contDiffAt_one
    (base : TensorField) (scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (hbase : ContDiffAt ℝ 2 base point)
    (hscalar : ContDiffAt ℝ 3 scalar point) :
    ContDiffAt ℝ 1 (coordinateHessian base scalar) point := by
  have hpartial (index : SpatialIndex) : ContDiffAt ℝ 2 (partialDerivative index scalar) point :=
    (hscalar.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  apply contDiffAt_pi.mpr
  intro first
  apply contDiffAt_pi.mpr
  intro second
  have hsecond := ((hpartial second).fderiv_right (m := 1) (by norm_num)).clm_apply
    (show ContDiffAt ℝ 1 (fun _ : SpatialPoint => spatialDirection first) point from contDiffAt_const)
  apply hsecond.sub
  apply ContDiffAt.sum
  intro output _
  exact (contDiffAt_coordinateChristoffel_order 1 hbase hpositive.det_pos.ne' output first second).mul
    ((hpartial output).of_le (by norm_num))

private theorem symmetricDifferentials_contDiffAt_one
    (first second : SpatialPoint → ℝ) {point : SpatialPoint}
    (hfirst : ContDiffAt ℝ 2 first point) (hsecond : ContDiffAt ℝ 2 second point) :
    ContDiffAt ℝ 1 (symmetricDifferentials first second) point := by
  have hfirstPartial (index : SpatialIndex) : ContDiffAt ℝ 1 (partialDerivative index first) point :=
    (hfirst.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hsecondPartial (index : SpatialIndex) : ContDiffAt ℝ 1 (partialDerivative index second) point :=
    (hsecond.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  apply contDiffAt_pi.mpr
  intro row
  apply contDiffAt_pi.mpr
  intro column
  exact ((hfirstPartial row).mul (hsecondPartial column)).add
    ((hsecondPartial row).mul (hfirstPartial column))

private theorem momentumDensity_add
    (base first second : TensorField) {point : SpatialPoint}
    (hbase : ContDiffAt ℝ 1 base point) (hpositive : (base point).PosDef)
    (hfirst : ContDiffAt ℝ 1 first point) (hsecond : ContDiffAt ℝ 1 second point)
    (index : SpatialIndex) :
    momentumDensity base (fun other => first other + second other) point index =
      momentumDensity base first point index + momentumDensity base second point index := by
  have hpartial (direction row column : SpatialIndex) :
      partialDerivative direction (fun other => (first other + second other) row column) point =
        partialDerivative direction (fun other => first other row column) point +
          partialDerivative direction (fun other => second other row column) point := by
    exact congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection direction))
      (fderiv_fun_add
        ((tensorEntryMap row column).differentiableAt.comp point (hfirst.differentiableAt one_ne_zero))
        ((tensorEntryMap row column).differentiableAt.comp point (hsecond.differentiableAt one_ne_zero)))
  have hdiv : tensorDivergence base (fun other => first other + second other) point index =
      tensorDivergence base first point index + tensorDivergence base second point index := by
    unfold tensorDivergence
    simp only [Matrix.add_apply] at hpartial
    simp only [hpartial, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro row _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro column _
    ring
  have htrace : tensorTrace base (fun other => first other + second other) =
      (fun other => tensorTrace base first other + tensorTrace base second other) := by
    funext other
    simp only [tensorTrace, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  have hinverse := contDiffAt_tensor_inverse_order 1 hbase hpositive.det_pos.ne'
  have htraceFirst : ContDiffAt ℝ 1 (tensorTrace base first) point := by
    unfold tensorTrace
    apply ContDiffAt.sum
    intro row _
    apply ContDiffAt.sum
    intro column _
    exact ((tensorEntryMap row column).contDiff.contDiffAt.comp point hinverse).mul
      ((tensorEntryMap row column).contDiff.contDiffAt.comp point hfirst)
  have htraceSecond : ContDiffAt ℝ 1 (tensorTrace base second) point := by
    unfold tensorTrace
    apply ContDiffAt.sum
    intro row _
    apply ContDiffAt.sum
    intro column _
    exact ((tensorEntryMap row column).contDiff.contDiffAt.comp point hinverse).mul
      ((tensorEntryMap row column).contDiff.contDiffAt.comp point hsecond)
  have htraceDerivative : partialDerivative index
      (tensorTrace base (fun other => first other + second other)) point =
      partialDerivative index (tensorTrace base first) point +
        partialDerivative index (tensorTrace base second) point := by
    rw [htrace]
    exact congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection index))
      (fderiv_fun_add (htraceFirst.differentiableAt one_ne_zero)
        (htraceSecond.differentiableAt one_ne_zero))
  unfold momentumDensity
  rw [hdiv, htraceDerivative]
  ring

theorem momentumDensity_unnormalizedTensor
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hbase : ContDiffAt ℝ 2 base point) (hlapse : ContDiffAt ℝ 2 lapse point)
    (hfunction : ContDiffAt ℝ 3 function point) (index : SpatialIndex) :
    momentumDensity base (unnormalizedTensor base lapse function) point index =
      lapse point * momentumDensity base (coordinateHessian base function) point index +
        coordinateLaplacian base lapse point * partialDerivative index function point -
        ∑ row, coordinateHessian base lapse point index row * coordinateGradient base function point row := by
  have hbaseOne := hbase.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hfunctionTwo := hfunction.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  have hHessian := hessian_contDiffAt_one base function hpositive hbase hfunction
  have hscaled := (hlapse.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).smul hHessian
  have hsymmetricProduct := symmetricDifferentials_contDiffAt_one lapse function hlapse hfunctionTwo
  unfold unnormalizedTensor
  rw [momentumDensity_add base
    (fun other => lapse other • coordinateHessian base function other)
    (symmetricDifferentials lapse function) hbaseOne hpositive hscaled hsymmetricProduct]
  rw [momentumDensity_scalar_mul base (coordinateHessian base function) lapse hbaseOne
    hHessian hpositive (hlapse.differentiableAt (by norm_num)),
    momentumDensity_symmetricDifferentials base lapse function hbaseOne hpositive hsymmetric hlapse hfunctionTwo]
  have hcross : (∑ first, ∑ second, (base point)⁻¹ first second *
      partialDerivative first lapse point * coordinateHessian base function point second index) =
      ∑ row, coordinateHessian base function point index row * coordinateGradient base lapse point row := by
    have hinverse := hpositive.inv.isHermitian.isSymm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro row _
    have hHsym : coordinateHessian base function point row index =
        coordinateHessian base function point index row := by
      have hp := hfunctionTwo.isSymmSndFDerivAt (by norm_num)
        (spatialDirection row) (spatialDirection index)
      have hconnection (output : SpatialIndex) : coordinateChristoffel base point output row index =
          coordinateChristoffel base point output index row := by
        unfold coordinateChristoffel
        congr 1
        apply Finset.sum_congr rfl
        intro contracted _
        rw [hsymmetric contracted index, hsymmetric row contracted, hsymmetric row index]
        ring
      simp only [coordinateHessian, Elliptic.secondPartial_eq_fderiv_fderiv hfunctionTwo,
        hp, hconnection]
    rw [hHsym]
    simp only [coordinateGradient, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro column _
    rw [hinverse.apply row column]
    ring
  rw [hcross]
  dsimp only [coordinateLaplacian]
  ring

theorem unnormalizedTensor_contDiffAt_one
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (hbase : ContDiffAt ℝ 2 base point)
    (hlapse : ContDiffAt ℝ 2 lapse point) (hfunction : ContDiffAt ℝ 3 function point) :
    ContDiffAt ℝ 1 (unnormalizedTensor base lapse function) point := by
  have hhessian := hessian_contDiffAt_one base function hpositive hbase hfunction
  have hcross := symmetricDifferentials_contDiffAt_one lapse function hlapse
    (hfunction.of_le (by norm_num))
  simpa only [unnormalizedTensor, Pi.add_apply, Pi.smul_apply] using!
    ((hlapse.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)).smul hhessian).add hcross

theorem auxiliaryTensor_eq_normalized_unnormalizedTensor
    (base : TensorField) (lapse function : SpatialPoint → ℝ) :
    auxiliaryTensor base lapse function =
      fun point => -(weight base lapse function point)⁻¹ •
        unnormalizedTensor base lapse function point := by
  funext point
  ext row column
  simp only [auxiliaryTensor, unnormalizedTensor, symmetricDifferentials,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, div_eq_mul_inv]
  ring

private theorem negativeInverseWeight_derivative
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (hbase : ContDiffAt ℝ 1 base point)
    (hlapse : ContDiffAt ℝ 1 lapse point) (hfunction : ContDiffAt ℝ 2 function point)
    (direction : SpatialIndex) :
    partialDerivative direction (fun other => -(weight base lapse function other)⁻¹) point =
      partialDerivative direction (weight base lapse function) point /
        (weight base lapse function point) ^ 2 := by
  have hweight := weight_contDiffAt_order 1 base lapse function hpositive hbase hlapse hfunction
  have hderivative := ((hasFDerivAt_inv
    (weight_pos base lapse function hpositive).ne').comp point
      (hweight.differentiableAt one_ne_zero).hasFDerivAt).neg
  have hevaluated := congrArg
    (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection direction))
      hderivative.fderiv
  simpa only [partialDerivative, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, mul_neg, neg_neg, div_eq_mul_inv, Pi.neg_apply, Pi.inv_apply,
    Function.comp_apply] using! hevaluated

theorem momentumDensity_auxiliaryTensor
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef)
    (hsymmetric : ∀ row column, (fun other => base other row column) =
      (fun other => base other column row))
    (hbase : ContDiffAt ℝ 2 base point) (hlapse : ContDiffAt ℝ 2 lapse point)
    (hfunction : ContDiffAt ℝ 3 function point) (index : SpatialIndex) :
    momentumDensity base (auxiliaryTensor base lapse function) point index =
      -(lapse point * momentumDensity base (coordinateHessian base function) point index +
          coordinateLaplacian base lapse point * partialDerivative index function point -
          ∑ row, coordinateHessian base lapse point index row *
            coordinateGradient base function point row) / weight base lapse function point +
        ((∑ row, ∑ column, (base point)⁻¹ row column *
            partialDerivative row (weight base lapse function) point *
            unnormalizedTensor base lapse function point column index) -
          partialDerivative index (weight base lapse function) point *
            tensorTrace base (unnormalizedTensor base lapse function) point) /
          (weight base lapse function point) ^ 2 := by
  have hbaseOne := hbase.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hlapseOne := hlapse.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hfunctionTwo := hfunction.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  have hweight := weight_contDiffAt_order 1 base lapse function hpositive
    hbaseOne hlapseOne hfunctionTwo
  have hscalar : DifferentiableAt ℝ
      (fun other => -(weight base lapse function other)⁻¹) point := by
    simpa only [Pi.neg_apply, Pi.inv_apply] using!
      ((hweight.differentiableAt one_ne_zero).inv
        (weight_pos base lapse function hpositive).ne').neg
  have hregular := unnormalizedTensor_contDiffAt_one base lapse function hpositive
    hbase hlapse hfunction
  have hproduct := momentumDensity_scalar_mul base (unnormalizedTensor base lapse function)
    (fun other => -(weight base lapse function other)⁻¹) hbaseOne hregular hpositive hscalar index
  rw [← auxiliaryTensor_eq_normalized_unnormalizedTensor base lapse function] at hproduct
  simp_rw [negativeInverseWeight_derivative base lapse function hpositive
    hbaseOne hlapseOne hfunctionTwo] at hproduct
  have hcontract :
      (∑ row, ∑ column, (base point)⁻¹ row column *
          (partialDerivative row (weight base lapse function) point /
            (weight base lapse function point) ^ 2) *
          unnormalizedTensor base lapse function point column index) =
        (∑ row, ∑ column, (base point)⁻¹ row column *
          partialDerivative row (weight base lapse function) point *
          unnormalizedTensor base lapse function point column index) /
            (weight base lapse function point) ^ 2 := by
    simp only [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro column _
    ring
  rw [hcontract, momentumDensity_unnormalizedTensor base lapse function hpositive
    hsymmetric hbase hlapse hfunction] at hproduct
  calc
    _ = _ := hproduct
    _ = _ := by ring

end

end JSPPenrose.WarpedGraph
