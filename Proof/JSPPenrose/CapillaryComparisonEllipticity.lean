module

public import JSPPenrose.CoupledViscousCoordinatePrincipal
public import JSPPenrose.AxialSchurContact
public import JSPPenrose.CoupledDenominatorGrowth

/-!
Positivity and bounds for the viscosity-normalized principal matrix.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Matrix
open scoped BigOperators ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise

private theorem rank_one_quadratic (column vector : CartesianPoint) :
    vector ⬝ᵥ (Matrix.vecMulVec column column *ᵥ vector) = (vector ⬝ᵥ column) ^ 2 := by
  change (∑ row, vector row * ∑ col, (column row * column col) * vector col) = _
  calc
    _ = ∑ row, (vector row * column row) * (column ⬝ᵥ vector) := by
      apply Finset.sum_congr rfl
      intro row _
      have hrow : (∑ col, (column row * column col) * vector col) =
          column row * (column ⬝ᵥ vector) := by
        simp only [dotProduct, Finset.mul_sum, mul_assoc]
      rw [hrow]
      ring
    _ = (vector ⬝ᵥ column) * (column ⬝ᵥ vector) := by
      simp only [dotProduct, Finset.sum_mul]
    _ = _ := by rw [dotProduct_comm column vector]; ring

private theorem rank_modified_bounds (matrix : CovariantTensor) (hmatrix : matrix.PosDef)
    (covector : CartesianPoint) (hcovector : covector ≠ 0)
    (axial : ℝ) (haxial : 0 < axial) (haxialUpper : axial ≤ 1) :
    let modified := matrix - ((1 - axial) / (covector ⬝ᵥ (matrix *ᵥ covector))) •
      Matrix.vecMulVec (matrix *ᵥ covector) (matrix *ᵥ covector)
    modified.PosDef ∧ ∀ vector : CartesianPoint,
      axial * (vector ⬝ᵥ (matrix *ᵥ vector)) ≤ vector ⬝ᵥ (modified *ᵥ vector) ∧
      vector ⬝ᵥ (modified *ᵥ vector) ≤ vector ⬝ᵥ (matrix *ᵥ vector) := by
  dsimp only
  let normSq := covector ⬝ᵥ (matrix *ᵥ covector)
  let factor := (1 - axial) / normSq
  let modified := matrix - factor • Matrix.vecMulVec (matrix *ᵥ covector) (matrix *ᵥ covector)
  have hnorm : 0 < normSq := by
    simpa only [normSq, star_trivial] using hmatrix.dotProduct_mulVec_pos hcovector
  have hfactor : 0 ≤ factor := div_nonneg (sub_nonneg.mpr haxialUpper) hnorm.le
  have hquadratic (vector : CartesianPoint) :
      vector ⬝ᵥ (modified *ᵥ vector) = vector ⬝ᵥ (matrix *ᵥ vector) -
        factor * (vector ⬝ᵥ (matrix *ᵥ covector)) ^ 2 := by
    simp only [modified, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, rank_one_quadratic]
  have hbounds (vector : CartesianPoint) :
      axial * (vector ⬝ᵥ (matrix *ᵥ vector)) ≤ vector ⬝ᵥ (modified *ᵥ vector) ∧
      vector ⬝ᵥ (modified *ᵥ vector) ≤ vector ⬝ᵥ (matrix *ᵥ vector) := by
    have hcauchy : (vector ⬝ᵥ (matrix *ᵥ covector)) ^ 2 ≤
        (vector ⬝ᵥ (matrix *ᵥ vector)) * normSq := by
      simpa only [star_trivial, normSq, pow_two] using
        hmatrix.star_dotProduct_mulVec_mul_le vector covector
    have hscaled := mul_le_mul_of_nonneg_left hcauchy hfactor
    have hcancel : factor * ((vector ⬝ᵥ (matrix *ᵥ vector)) * normSq) =
        (1 - axial) * (vector ⬝ᵥ (matrix *ᵥ vector)) := by
      dsimp only [factor]
      field_simp [hnorm.ne']
      <;> ring
    rw [hcancel] at hscaled
    rw [hquadratic]
    constructor
    · nlinarith only [hscaled]
    · exact sub_le_self _ (mul_nonneg hfactor (sq_nonneg _))
  refine ⟨?_, hbounds⟩
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro row column
    have hsym : matrix column row = matrix row column := by
      simpa only [star_trivial] using hmatrix.isHermitian.apply row column
    change matrix column row - factor *
        ((matrix *ᵥ covector) column * (matrix *ᵥ covector) row) =
      matrix row column - factor *
        ((matrix *ᵥ covector) row * (matrix *ᵥ covector) column)
    rw [hsym]
    ring
  · intro vector hvector
    have hpositive : 0 < vector ⬝ᵥ (matrix *ᵥ vector) := by
      simpa only [star_trivial] using hmatrix.dotProduct_mulVec_pos hvector
    simpa only [star_trivial] using (mul_pos haxial hpositive).trans_le (hbounds vector).1

theorem coordinateViscousPrincipal_eq_axial_modification
    (base : TensorField) (lapse : ℝ → ℝ) (height scalar : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpositive : (base point).PosDef)
    (hlapse : ∀ time, 0 < lapse time) (hmonotone : Monotone lapse)
    (viscosity : ℝ) (hviscosity : 0 ≤ viscosity)
    (hnonzero : WarpedGraph.gradientPairing base scalar scalar point ≠ 0) :
    coordinateViscousCoupledPrincipal base lapse height scalar viscosity point =
      (base point)⁻¹ -
        ((1 - coordinateViscousAxialCoefficient base lapse height scalar viscosity point) /
          WarpedGraph.gradientPairing base scalar scalar point) •
            Matrix.vecMulVec (coordinateGradient base scalar point) (coordinateGradient base scalar point) := by
  have hnorm := coordinateSquaredSlope_nonneg base scalar hpositive
  have hdenominator : 0 < 1 + lapse (height point) ^ 2 *
      WarpedGraph.gradientPairing base scalar scalar point := by positivity
  have hweight : 0 < coordinateFluxWeight base lapse height scalar point :=
    div_pos (hlapse (height point)) (Real.sqrt_pos.mpr hdenominator)
  have hnormalizer := (add_pos_of_pos_of_nonneg hweight hviscosity).ne'
  rw [coordinateViscousCoupledPrincipal,
    coordinatePrincipal_eq_axial_modification base lapse height scalar hpositive hlapse hmonotone hnonzero]
  let weight := coordinateFluxWeight base lapse height scalar point
  let axial := coordinateAxialCoefficient base lapse height scalar point
  let normSq := WarpedGraph.gradientPairing base scalar scalar point
  let gradient := coordinateGradient base scalar point
  ext row column
  change (weight + viscosity)⁻¹ *
      (weight * ((base point)⁻¹ row column - ((1 - axial) / normSq) *
        (gradient row * gradient column)) + viscosity * (base point)⁻¹ row column) =
    (base point)⁻¹ row column - ((1 - (weight * axial + viscosity) / (weight + viscosity)) / normSq) *
      (gradient row * gradient column)
  change weight + viscosity ≠ 0 at hnormalizer
  change normSq ≠ 0 at hnonzero
  field_simp [hnormalizer, hnonzero]
  <;> ring

theorem coordinate_viscous_principal_bounds
    (base : TensorField) (lapse : ℝ → ℝ) (height scalar : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpositive : (base point).PosDef)
    (hlapse : ∀ time, 0 < lapse time) (hmonotone : Monotone lapse)
    (viscosity : ℝ) (hviscosity : 0 ≤ viscosity)
    (hnonzero : (fun index => partialDerivative index scalar point) ≠ 0)
    (upper : ℝ) (hupper : 0 ≤ upper)
    (hmatrixUpper : ∀ vector : CartesianPoint,
      vector ⬝ᵥ ((base point)⁻¹ *ᵥ vector) ≤ upper * (vector ⬝ᵥ vector)) :
    (coordinateViscousCoupledPrincipal base lapse height scalar viscosity point).PosDef ∧
      (∀ vector : CartesianPoint,
        coordinateViscousAxialCoefficient base lapse height scalar viscosity point *
          (vector ⬝ᵥ ((base point)⁻¹ *ᵥ vector)) ≤
            vector ⬝ᵥ (coordinateViscousCoupledPrincipal base lapse height scalar viscosity point *ᵥ vector)) ∧
      (∀ row column, |coordinateViscousCoupledPrincipal base lapse height scalar viscosity point row column| ≤ upper) := by
  let covector : CartesianPoint := fun index => partialDerivative index scalar point
  have hnorm : 0 < WarpedGraph.gradientPairing base scalar scalar point := by
    simpa only [WarpedGraph.gradientPairing, coordinateGradient, dotProduct, Matrix.mulVec,
      star_trivial, covector] using hpositive.inv.dotProduct_mulVec_pos hnonzero
  have haxial : 0 < coordinateAxialCoefficient base lapse height scalar point := by
    unfold coordinateAxialCoefficient
    exact div_pos (by norm_num) (mul_pos (by positivity)
      (normSquareResponse_pos lapse hlapse hmonotone _ _ hnorm.le))
  have hbounds := normSquareViscousAxialCoefficient_bounds lapse hlapse hmonotone
    (height point) _ viscosity hnorm.le hviscosity
  change coordinateAxialCoefficient base lapse height scalar point ≤
    coordinateViscousAxialCoefficient base lapse height scalar viscosity point ∧
    coordinateViscousAxialCoefficient base lapse height scalar viscosity point ≤ 1 at hbounds
  have hmodified := rank_modified_bounds ((base point)⁻¹) hpositive.inv covector hnonzero
    (coordinateViscousAxialCoefficient base lapse height scalar viscosity point)
    (haxial.trans_le hbounds.1) hbounds.2
  have hformula := coordinateViscousPrincipal_eq_axial_modification base lapse height scalar
    hpositive hlapse hmonotone viscosity hviscosity hnorm.ne'
  change coordinateViscousCoupledPrincipal base lapse height scalar viscosity point =
    (base point)⁻¹ - ((1 - coordinateViscousAxialCoefficient base lapse height scalar viscosity point) /
      (covector ⬝ᵥ ((base point)⁻¹ *ᵥ covector))) •
        Matrix.vecMulVec ((base point)⁻¹ *ᵥ covector) ((base point)⁻¹ *ᵥ covector) at hformula
  rw [← hformula] at hmodified
  refine ⟨hmodified.1, fun vector => (hmodified.2 vector).1, ?_⟩
  have hdiagonal (index : SpatialIndex) :
      coordinateViscousCoupledPrincipal base lapse height scalar viscosity point index index ≤ upper := by
    have h := (hmodified.2 (Pi.single index 1)).2.trans (hmatrixUpper (Pi.single index 1))
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using h
  intro row column
  have hcauchy : coordinateViscousCoupledPrincipal base lapse height scalar viscosity point row column ^ 2 ≤
      coordinateViscousCoupledPrincipal base lapse height scalar viscosity point row row *
        coordinateViscousCoupledPrincipal base lapse height scalar viscosity point column column := by
    simpa [pow_two, Matrix.mulVec_single_one, Matrix.col_apply] using
      hmodified.1.star_dotProduct_mulVec_mul_le (Pi.single row 1) (Pi.single column 1)
  have hproduct := mul_le_mul (hdiagonal row) (hdiagonal column) hmodified.1.diag_pos.le hupper
  have hsquare : |coordinateViscousCoupledPrincipal base lapse height scalar viscosity point row column| ^ 2 ≤ upper ^ 2 := by
    rw [sq_abs]
    exact hcauchy.trans (by simpa only [pow_two] using hproduct)
  exact (sq_le_sq₀ (abs_nonneg _) hupper).mp hsquare

end
end JSPPenrose.CoupledWarp
