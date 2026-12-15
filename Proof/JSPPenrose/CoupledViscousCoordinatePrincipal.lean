module

public import JSPPenrose.CoupledCoordinateAxial
public import JSPPenrose.CoupledViscousMatrixVariation
public import JSPPenrose.EuclideanContactAlignment

/-!
The actual viscosity-normalized coordinate operator has the same Schur
form with the viscosity-normalized axial coefficient at an aligned contact.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Matrix
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

def coordinateViscousAxialCoefficient (base : TensorField) (lapse : ℝ → ℝ)
    (height function : SpatialPoint → ℝ) (viscosity : ℝ) (point : SpatialPoint) : ℝ :=
  normSquareViscousAxialCoefficient lapse (height point)
    (WarpedGraph.gradientPairing base function function point) viscosity

def coordinateViscousCoupledPrincipal (base : TensorField) (lapse : ℝ → ℝ)
    (height function : SpatialPoint → ℝ) (viscosity : ℝ) : TensorField := fun point =>
  (coordinateFluxWeight base lapse height function point + viscosity)⁻¹ •
    (coordinateFluxWeight base lapse height function point •
        coordinateCoupledPrincipal base lapse height function point + viscosity • (base point)⁻¹)

theorem coordinateViscousPrincipal_eq_schur_of_aligned_slope
    (base : TensorField) (lapse : ℝ → ℝ) (height function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpositive : (base point).PosDef)
    (hlapse : ∀ time, 0 < lapse time) (hmonotone : Monotone lapse)
    (amplitude viscosity : ℝ) (hamplitude : amplitude ≠ 0) (hviscosity : 0 ≤ viscosity)
    (haligned : (fun index => partialDerivative index function point) =
      amplitude • (Pi.single (0 : SpatialIndex) (1 : ℝ))) :
    coordinateViscousCoupledPrincipal base lapse height function viscosity point =
      AxialSchur.modifiedMatrix ((base point)⁻¹)
        (coordinateViscousAxialCoefficient base lapse height function viscosity point) := by
  have hnorm := coordinateSquaredSlope_nonneg base function hpositive
  have hdenominator : 0 < 1 + lapse (height point) ^ 2 *
      WarpedGraph.gradientPairing base function function point := by positivity
  have hweight : 0 < coordinateFluxWeight base lapse height function point :=
    div_pos (hlapse (height point)) (Real.sqrt_pos.mpr hdenominator)
  have hnormalizer : coordinateFluxWeight base lapse height function point + viscosity ≠ 0 :=
    (add_pos_of_pos_of_nonneg hweight hviscosity).ne'
  rw [coordinateViscousCoupledPrincipal,
    coordinatePrincipal_eq_schur_of_aligned_slope base lapse height function hpositive
      hlapse hmonotone amplitude hamplitude haligned]
  exact modifiedMatrix_weighted_normalization ((base point)⁻¹)
    (coordinateFluxWeight base lapse height function point)
    (coordinateAxialCoefficient base lapse height function point) viscosity hnormalizer hpositive.inv.diag_pos.ne'

theorem coordinateViscousAxial_eq_profileMatrix
    (base : TensorField) (height prescribed function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpositive : (base point).PosDef)
    (scale viscosity : ℝ) (hscale : 0 < scale)
    (hequation : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base function function point) (height point) = prescribed point) :
    coordinateViscousAxialCoefficient base (profileLapse scale) height function viscosity point =
      profileMatrixViscousAxial scale hscale ((base point)⁻¹) (prescribed point)
        (fun index => partialDerivative index function point) viscosity := by
  have hheight := coordinateProfileHeight_eq base function hpositive scale hscale
    (height point) (prescribed point) hequation
  have hnorm : WarpedGraph.gradientPairing base function function point =
      (fun index => partialDerivative index function point) ⬝ᵥ
        ((base point)⁻¹ *ᵥ (fun index => partialDerivative index function point)) := rfl
  unfold coordinateViscousAxialCoefficient profileMatrixViscousAxial
  rw [hheight, hnorm]

end

end JSPPenrose.CoupledWarp

namespace JSPPenrose.EuclideanContactAlignment

noncomputable section

open Matrix
open scoped ContDiff Matrix Matrix.Norms.Elementwise

theorem fluxWeight_rotated (rotation : Rotation) (base : TensorField)
    (lapse : ℝ → ℝ) (height scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base (rotation.symm point)).PosDef)
    (hscalar : DifferentiableAt ℝ scalar (rotation.symm point)) :
    CoupledWarp.coordinateFluxWeight (rotatedMetric rotation base) lapse
      (rotatedScalar rotation height) (rotatedScalar rotation scalar) point =
      CoupledWarp.coordinateFluxWeight base lapse height scalar (rotation.symm point) := by
  unfold CoupledWarp.coordinateFluxWeight
  rw [metricSlope_rotated rotation base scalar hpositive hscalar]
  rfl

theorem viscousAxialCoefficient_rotated (rotation : Rotation) (base : TensorField)
    (lapse : ℝ → ℝ) (height scalar : SpatialPoint → ℝ) (viscosity : ℝ) {point : SpatialPoint}
    (hpositive : (base (rotation.symm point)).PosDef)
    (hscalar : DifferentiableAt ℝ scalar (rotation.symm point)) :
    CoupledWarp.coordinateViscousAxialCoefficient (rotatedMetric rotation base) lapse
      (rotatedScalar rotation height) (rotatedScalar rotation scalar) viscosity point =
      CoupledWarp.coordinateViscousAxialCoefficient base lapse height scalar viscosity (rotation.symm point) := by
  unfold CoupledWarp.coordinateViscousAxialCoefficient
  rw [metricSlope_rotated rotation base scalar hpositive hscalar]
  rfl

theorem viscousPrincipal_rotated (rotation : Rotation) (base : TensorField)
    (lapse : ℝ → ℝ) (height scalar : SpatialPoint → ℝ) (viscosity : ℝ) {point : SpatialPoint}
    (hpositive : (base (rotation.symm point)).PosDef)
    (hscalar : DifferentiableAt ℝ scalar (rotation.symm point)) :
    CoupledWarp.coordinateViscousCoupledPrincipal (rotatedMetric rotation base) lapse
      (rotatedScalar rotation height) (rotatedScalar rotation scalar) viscosity point =
      rotationMatrix rotation *
        CoupledWarp.coordinateViscousCoupledPrincipal base lapse height scalar viscosity (rotation.symm point) *
          rotationMatrix rotation.symm := by
  unfold CoupledWarp.coordinateViscousCoupledPrincipal
  rw [fluxWeight_rotated rotation base lapse height scalar hpositive hscalar,
    coupledPrincipal_rotated rotation base lapse height scalar hpositive hscalar,
    rotatedMetric_inverse rotation base hpositive]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]

end

end JSPPenrose.EuclideanContactAlignment
