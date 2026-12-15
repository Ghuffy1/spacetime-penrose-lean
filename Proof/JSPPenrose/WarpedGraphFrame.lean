module

public import JSPPenrose.WarpedGraphPulledCurvature
public import JSPPenrose.WarpedGraphRegularity

/-!
The actual tangent frame and unit normal for the variable-lapse graph metric.
The connection in these formulas is the explicit pulled connection.
-/

@[expose] public section

set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WarpedGraph

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

def graphTangent (lapse function : SpatialPoint → ℝ) (point : SpatialPoint)
    (index : SpatialIndex) : Option SpatialIndex → ℝ :=
  fun slot => match slot with
    | none => lapse point * partialDerivative index function point
    | some row => (Pi.single index (1 : ℝ) : SpatialIndex → ℝ) row

def graphNormal (base : TensorField) (lapse function : SpatialPoint → ℝ)
    (point : SpatialPoint) : Option SpatialIndex → ℝ :=
  fun slot => match slot with
    | none => (weight base lapse function point)⁻¹
    | some row => (-lapse point / weight base lapse function point) *
        coordinateGradient base function point row

def liftedPair (base : TensorField) (point : SpatialPoint)
    (first second : Option SpatialIndex → ℝ) : ℝ :=
  (fun row => first (some row)) ⬝ᵥ
      (base point *ᵥ (fun row => second (some row))) + first none * second none

def pulledDerivative (base : TensorField) (lapse function : SpatialPoint → ℝ)
    (field : SpatialPoint → Option SpatialIndex → ℝ) (point : SpatialPoint)
    (direction : SpatialIndex) : Option SpatialIndex → ℝ :=
  fun output => partialDerivative direction (fun other => field other output) point +
    ∑ input, pulledConnection base lapse function point direction output input * field point input

private theorem sum_option (expression : Option SpatialIndex → ℝ) :
    (∑ index, expression index) = expression none + ∑ index, expression (some index) := by
  exact Fintype.sum_option expression

private theorem sum_single_swap (values : SpatialIndex → ℝ) (index : SpatialIndex) :
    (∑ other, values other * (Pi.single other (1 : ℝ) : SpatialIndex → ℝ) index) = values index := by
  classical
  rw [Finset.sum_eq_single index]
  · simp
  · intro other _ hother
    simp [Pi.single_eq_of_ne hother.symm]
  · simp

private theorem lowered_gradient (base : TensorField) (function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpositive : (base point).PosDef) :
    base point *ᵥ coordinateGradient base function point =
      fun index => partialDerivative index function point := by
  change base point *ᵥ ((base point)⁻¹ *ᵥ (fun index => partialDerivative index function point)) = _
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpositive.isUnit),
    Matrix.one_mulVec]

theorem liftedPair_graphTangent (base : TensorField) (lapse function : SpatialPoint → ℝ)
    (point : SpatialPoint) (first second : SpatialIndex) :
    liftedPair base point (graphTangent lapse function point first)
      (graphTangent lapse function point second) = metric base lapse function point first second := by
  change Pi.single first (1 : ℝ) ⬝ᵥ (base point *ᵥ Pi.single second (1 : ℝ)) +
    (lapse point * partialDerivative first function point) *
      (lapse point * partialDerivative second function point) = _
  rw [Matrix.mulVec_single_one, single_one_dotProduct]
  change base point first second + _ = _
  simp only [metric, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  ring

theorem liftedPair_graphTangent_normal
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (index : SpatialIndex) :
    liftedPair base point (graphTangent lapse function point index)
      (graphNormal base lapse function point) = 0 := by
  change Pi.single index (1 : ℝ) ⬝ᵥ
      (base point *ᵥ ((-lapse point / weight base lapse function point) •
        coordinateGradient base function point)) +
      (lapse point * partialDerivative index function point) *
        (weight base lapse function point)⁻¹ = 0
  rw [Matrix.mulVec_smul, dotProduct_smul, lowered_gradient base function hpositive,
    single_dotProduct]
  simp only [smul_eq_mul, one_mul]
  ring

theorem liftedPair_graphNormal_self
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) :
    liftedPair base point (graphNormal base lapse function point)
      (graphNormal base lapse function point) = 1 := by
  have hweight := (weight_pos base lapse function hpositive).ne'
  have hsquare : (weight base lapse function point) ^ 2 =
      1 + lapse point ^ 2 * ((fun index => partialDerivative index function point) ⬝ᵥ
        coordinateGradient base function point) :=
    Real.sq_sqrt (denominator_pos base lapse function hpositive).le
  change ((-lapse point / weight base lapse function point) • coordinateGradient base function point) ⬝ᵥ
      (base point *ᵥ ((-lapse point / weight base lapse function point) •
        coordinateGradient base function point)) +
      (weight base lapse function point)⁻¹ * (weight base lapse function point)⁻¹ = 1
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    lowered_gradient base function hpositive, dotProduct_comm]
  simp only [smul_eq_mul]
  calc
    _ = (weight base lapse function point)⁻¹ ^ 2 *
        (1 + lapse point ^ 2 * ((fun index => partialDerivative index function point) ⬝ᵥ
          coordinateGradient base function point)) := by ring
    _ = (weight base lapse function point)⁻¹ ^ 2 *
        (weight base lapse function point) ^ 2 := by rw [hsquare]
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hweight, one_pow]

private theorem inverse_lapse_gradient
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (output : SpatialIndex) :
    coordinateGradient (metric base lapse function) lapse point output =
      coordinateGradient base lapse point output -
        (lapse point ^ 2 / denominator base lapse function point) *
          coordinateGradient base function point output * gradientPairing base lapse function point := by
  change ((metric base lapse function point)⁻¹ *ᵥ
      (fun index => partialDerivative index lapse point)) output = _
  rw [metric_inverse base lapse function hpositive, Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hrank : Matrix.vecMulVec (coordinateGradient base function point)
      (coordinateGradient base function point) *ᵥ (fun index => partialDerivative index lapse point) =
      (gradientPairing base lapse function point) • coordinateGradient base function point := by
    ext row
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul, gradientPairing, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro column _
    ring
  rw [hrank]
  change coordinateGradient base lapse point output -
      (lapse point ^ 2 / denominator base lapse function point) *
        (gradientPairing base lapse function point * coordinateGradient base function point output) = _
  ring

private theorem christoffel_graph_form
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (hbase : ContDiffAt ℝ 1 base point)
    (hlapse : ContDiffAt ℝ 1 lapse point) (hfunction : ContDiffAt ℝ 2 function point)
    (output first second : SpatialIndex) :
    coordinateChristoffel (metric base lapse function) point output first second =
      coordinateChristoffel base point output first second -
        lapse point * partialDerivative first function point * partialDerivative second function point *
          coordinateGradient base lapse point output +
        (lapse point / weight base lapse function point) * coordinateGradient base function point output *
          gaussForm base lapse function point first second := by
  have hconnection := coordinateChristoffel_metric base lapse function hpositive
    (fun row column => (contDiffAt_pi.mp (contDiffAt_pi.mp hbase row) column).differentiableAt one_ne_zero)
    (hlapse.differentiableAt one_ne_zero) hfunction output first second
  rw [inverse_lapse_gradient base lapse function hpositive output] at hconnection
  have hweight := (weight_pos base lapse function hpositive).ne'
  have hsquare : (weight base lapse function point) ^ 2 = denominator base lapse function point :=
    Real.sq_sqrt (denominator_pos base lapse function hpositive).le
  have hscale : lapse point / weight base lapse function point *
      (weight base lapse function point)⁻¹ = lapse point / denominator base lapse function point := by
    rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← pow_two, hsquare, div_eq_mul_inv]
  have hshape : (lapse point / weight base lapse function point) * coordinateGradient base function point output *
      gaussForm base lapse function point first second =
      (lapse point / denominator base lapse function point) * coordinateGradient base function point output *
        (unnormalizedTensor base lapse function point first second +
          lapse point ^ 2 * gradientPairing base lapse function point *
            partialDerivative first function point * partialDerivative second function point) := by
    change (lapse point / weight base lapse function point) * coordinateGradient base function point output *
      ((weight base lapse function point)⁻¹ *
        (unnormalizedTensor base lapse function point first second +
          (lapse point ^ 2 * gradientPairing base lapse function point) *
            (partialDerivative first function point * partialDerivative second function point))) = _
    calc
      _ = (lapse point / weight base lapse function point * (weight base lapse function point)⁻¹) *
          coordinateGradient base function point output *
            (unnormalizedTensor base lapse function point first second +
              lapse point ^ 2 * gradientPairing base lapse function point *
                partialDerivative first function point * partialDerivative second function point) := by ring
      _ = _ := by rw [hscale]
  rw [hshape]
  simp only [unnormalizedTensor, symmetricDifferentials, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    _ = coordinateChristoffel base point output first second +
        (coordinateChristoffel (metric base lapse function) point output first second -
          coordinateChristoffel base point output first second) := by ring
    _ = _ := by rw [hconnection]; ring

private theorem pulledDerivative_graphTangent_horizontal
    (base : TensorField) (lapse function : SpatialPoint → ℝ) (point : SpatialPoint)
    (direction index output : SpatialIndex) :
    pulledDerivative base lapse function (fun other => graphTangent lapse function other index)
        point direction (some output) =
      coordinateChristoffel base point output direction index -
        lapse point * partialDerivative direction function point * partialDerivative index function point *
          coordinateGradient base lapse point output := by
  simp only [pulledDerivative, graphTangent, sum_option, pulledConnection, partialDerivative_const,
    zero_add]
  have h : (∑ x, coordinateChristoffel base point output direction x *
      (Pi.single index (1 : ℝ) : SpatialIndex → ℝ) x) =
      coordinateChristoffel base point output direction index :=
    dotProduct_single_one (coordinateChristoffel base point output direction) index
  rw [h]
  ring

private theorem pulledDerivative_graphTangent_vertical
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hlapse : ContDiffAt ℝ 1 lapse point) (hfunction : ContDiffAt ℝ 2 function point)
    (direction index : SpatialIndex) :
    pulledDerivative base lapse function (fun other => graphTangent lapse function other index)
        point direction none =
      lapse point * partialDerivative direction (partialDerivative index function) point +
        partialDerivative direction lapse point * partialDerivative index function point +
        partialDerivative direction function point * partialDerivative index lapse point := by
  have hpartial : DifferentiableAt ℝ (partialDerivative index function) point := ((hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := spatialDirection index))).differentiableAt one_ne_zero
  simp only [pulledDerivative, graphTangent, sum_option, pulledConnection, zero_mul,
    zero_add]
  rw [partialDerivative_mul (hlapse.differentiableAt one_ne_zero) hpartial]
  have hsum : (∑ column, (partialDerivative direction function point * partialDerivative column lapse point) *
      (Pi.single index (1 : ℝ) : SpatialIndex → ℝ) column) =
      partialDerivative direction function point * partialDerivative index lapse point := by
    exact dotProduct_single_one (fun j => partialDerivative direction function point * partialDerivative j lapse point) index
  rw [hsum]
  ring

theorem pulledDerivative_graphTangent
    (base : TensorField) (lapse function : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (hbase : ContDiffAt ℝ 1 base point)
    (hlapse : ContDiffAt ℝ 1 lapse point) (hfunction : ContDiffAt ℝ 2 function point)
    (direction index : SpatialIndex) :
    pulledDerivative base lapse function (fun other => graphTangent lapse function other index)
        point direction =
      (fun slot => ∑ output, coordinateChristoffel (metric base lapse function) point output direction index *
        graphTangent lapse function point output slot) +
      gaussForm base lapse function point direction index • graphNormal base lapse function point := by
  have hweight := (weight_pos base lapse function hpositive).ne'
  have hsquare : (weight base lapse function point) ^ 2 = denominator base lapse function point :=
    Real.sq_sqrt (denominator_pos base lapse function hpositive).le
  funext slot
  cases slot with
  | some output =>
      rw [pulledDerivative_graphTangent_horizontal]
      simp only [Pi.add_apply, Pi.smul_apply, graphTangent, graphNormal, smul_eq_mul]
      rw [sum_single_swap, christoffel_graph_form base lapse function hpositive hbase hlapse hfunction]
      ring
  | none =>
      rw [pulledDerivative_graphTangent_vertical base lapse function hlapse hfunction]
      simp only [Pi.add_apply, Pi.smul_apply, graphTangent, graphNormal, smul_eq_mul]
      have flip : gradientPairing base function lapse point =
          gradientPairing base lapse function point := by
        simp only [gradientPairing,coordinateGradient,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hpositive.inv.isHermitian.isSymm.apply i j]
        ring
      have hsum : (∑ output, coordinateChristoffel (metric base lapse function) point output direction index *
          (lapse point * partialDerivative output function point)) =
          lapse point * (∑ output, coordinateChristoffel base point output direction index *
            partialDerivative output function point) -
          lapse point ^ 2 * partialDerivative direction function point * partialDerivative index function point *
            gradientPairing base lapse function point +
          (lapse point ^ 2 / weight base lapse function point * gradientPairing base function function point) *
            gaussForm base lapse function point direction index := by
        calc
          _ = ∑ output, (
              lapse point * (coordinateChristoffel base point output direction index *
                partialDerivative output function point) -
              (lapse point ^ 2 * partialDerivative direction function point * partialDerivative index function point) *
                (partialDerivative output function point * coordinateGradient base lapse point output) +
              (lapse point ^ 2 / weight base lapse function point * gaussForm base lapse function point direction index) *
                (partialDerivative output function point * coordinateGradient base function point output)) := by
            apply Finset.sum_congr rfl
            intro output _
            rw [christoffel_graph_form base lapse function hpositive hbase hlapse hfunction]
            ring
          _ = lapse point * (∑ output, coordinateChristoffel base point output direction index *
                partialDerivative output function point) -
              (lapse point ^ 2 * partialDerivative direction function point * partialDerivative index function point) *
                gradientPairing base function lapse point +
              (lapse point ^ 2 / weight base lapse function point * gaussForm base lapse function point direction index) *
                gradientPairing base function function point := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
            rfl
          _ = _ := by rw [flip]; ring
      have hfactor : lapse point ^ 2 / weight base lapse function point *
          gradientPairing base function function point + (weight base lapse function point)⁻¹ =
          weight base lapse function point := by
        calc
          _ = (1 + lapse point ^ 2 * gradientPairing base function function point) /
              weight base lapse function point := by ring
          _ = (weight base lapse function point) ^ 2 / weight base lapse function point := by
            rw [show 1 + lapse point ^ 2 * gradientPairing base function function point =
              denominator base lapse function point from rfl, ← hsquare]
          _ = _ := by field_simp [hweight]
      have hshape : weight base lapse function point * gaussForm base lapse function point direction index =
          unnormalizedTensor base lapse function point direction index +
            lapse point ^ 2 * gradientPairing base lapse function point *
              partialDerivative direction function point * partialDerivative index function point := by
        change weight base lapse function point * ((weight base lapse function point)⁻¹ *
          (unnormalizedTensor base lapse function point direction index +
            (lapse point ^ 2 * gradientPairing base lapse function point) *
              (partialDerivative direction function point * partialDerivative index function point))) = _
        rw [← mul_assoc, mul_inv_cancel₀ hweight, one_mul]
        ring
      rw [hsum]
      symm
      calc
        _ = lapse point * (∑ output, coordinateChristoffel base point output direction index *
              partialDerivative output function point) -
            lapse point ^ 2 * partialDerivative direction function point * partialDerivative index function point *
              gradientPairing base lapse function point +
            (lapse point ^ 2 / weight base lapse function point * gradientPairing base function function point +
              (weight base lapse function point)⁻¹) * gaussForm base lapse function point direction index := by ring
        _ = _ := by
          rw [hfactor, hshape]
          simp only [unnormalizedTensor, symmetricDifferentials, coordinateHessian,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring

end

end JSPPenrose.WarpedGraph
