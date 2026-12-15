module

public import JSPPenrose.WeakViscousCoordinateFlux

/-!
The genuine weak derivative of the coordinate flux splits into its
principal action on the weak Hessian and the spatial coefficient term.
This algebraic identity is valid for arbitrary derivative data.
-/

@[expose] public section

namespace JSPPenrose.Jang

noncomputable section

open WeakRegularizedSource
open scoped RealInnerProductSpace

def coordinateSpatialFluxDerivative
    (density : ℝ) (coefficient : CovariantTensor) (vector : SpatialPoint)
    (densityDerivative : SpatialPoint →L[ℝ] ℝ)
    (coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint →L[ℝ] ℝ)
    (viscosity : ℝ) (direction : SpatialPoint) (row : SpatialIndex) : ℝ :=
  let weight := coefficientWeight (Elliptic.matrixCLM coefficient) vector
  let linear := (Elliptic.matrixCLM coefficient vector) row
  (weight⁻¹ + viscosity) * linear * densityDerivative direction +
    density * (weight⁻¹ + viscosity) *
      (∑ column : SpatialIndex, coefficientDerivative row column direction * vector column) -
    density * (weight ^ 3)⁻¹ * linear / 2 *
      (∑ first : SpatialIndex, ∑ second : SpatialIndex,
        coefficientDerivative first second direction * vector first * vector second)

theorem coordinateViscousFluxWeakDerivative_split
    (density : SpatialPoint → ℝ) (coefficient : TensorField) (vector : SpatialPoint → SpatialPoint)
    (densityDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (viscosity : ℝ) (point direction : SpatialPoint) (row : SpatialIndex)
    (hsymmetric : (Elliptic.matrixCLM (coefficient point)).IsSymmetric)
    (hpositive : 0 ≤ inner ℝ (Elliptic.matrixCLM (coefficient point) (vector point)) (vector point)) :
    coordinateViscousFluxWeakDerivative density coefficient vector densityDerivative
      coefficientDerivative vectorDerivative viscosity row point direction =
        density point *
          ((coefficientPrincipal (Elliptic.matrixCLM (coefficient point)) (vector point) +
            viscosity • Elliptic.matrixCLM (coefficient point))
              (WithLp.toLp 2 (fun index => vectorDerivative index point direction))) row +
        coordinateSpatialFluxDerivative (density point) (coefficient point) (vector point)
          (densityDerivative point) (fun first second => coefficientDerivative first second point)
          viscosity direction row := by
  let matrix := Elliptic.matrixCLM (coefficient point)
  let velocity : SpatialPoint := WithLp.toLp 2 (fun index => vectorDerivative index point direction)
  let weight := coefficientWeight matrix (vector point)
  let linear := matrix (vector point)
  have hweight : 0 < weight := Real.sqrt_pos.mpr (by change 0 < 1 + _; linarith)
  have hcoefficientSymmetry (first second : SpatialIndex) :
      coefficient point first second = coefficient point second first := by
    have h := hsymmetric (EuclideanSpace.single second 1) (EuclideanSpace.single first 1)
    simpa [Elliptic.matrixCLM_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right, PiLp.single_apply, Pi.single_apply] using h
  have hquadratic : metricRadicandWeakDerivative coefficient vector (fun _ => 1)
      coefficientDerivative vectorDerivative (fun _ => 0) point direction =
      2 * inner ℝ linear velocity +
        ∑ first : SpatialIndex, ∑ second : SpatialIndex,
          coefficientDerivative first second point direction * vector point first * vector point second := by
    have htranspose (first second : SpatialIndex) :
        coefficient point first second = coefficient point second first := hcoefficientSymmetry first second
    simp only [metricRadicandWeakDerivative, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.zero_apply, mul_zero, add_zero, PiLp.inner_apply, Real.inner_apply,
      velocity, linear, matrix, Elliptic.matrixCLM_apply, PiLp.toLp_apply,
      Fin.sum_univ_three]
    rw [htranspose 1 0, htranspose 2 0, htranspose 2 1]
    ring
  have hlinearDerivative : coordinateLinearWeakDerivative coefficient vector
      coefficientDerivative vectorDerivative row point direction =
      matrix velocity row + ∑ column : SpatialIndex,
        coefficientDerivative row column point direction * vector point column := by
    simp only [coordinateLinearWeakDerivative, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      matrix, velocity, Elliptic.matrixCLM_apply, PiLp.toLp_apply, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro column _
    ring
  have hprincipal : coefficientPrincipal matrix (vector point) velocity row =
      weight⁻¹ * matrix velocity row - (weight ^ 3)⁻¹ * inner ℝ linear velocity * linear row := by
    simp only [coefficientPrincipal, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, weight, linear, mul_assoc]
  change _ = density point *
    ((coefficientPrincipal matrix (vector point) + viscosity • matrix) velocity) row + _
  simp only [coordinateViscousFluxWeakDerivative, coordinateWeightWeakDerivative,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    PiLp.add_apply, PiLp.smul_apply, coordinateSpatialFluxDerivative]
  change density point * (weight⁻¹ + viscosity) *
      coordinateLinearWeakDerivative coefficient vector coefficientDerivative vectorDerivative row point direction +
      linear row * ((weight⁻¹ + viscosity) * densityDerivative point direction +
        density point * (-(weight ^ 2)⁻¹ *
          ((1 / (2 * weight)) * metricRadicandWeakDerivative coefficient vector (fun _ => 1)
            coefficientDerivative vectorDerivative (fun _ => 0) point direction))) =
    density point * (coefficientPrincipal matrix (vector point) velocity row + viscosity * matrix velocity row) +
      ((weight⁻¹ + viscosity) * linear row * densityDerivative point direction +
        density point * (weight⁻¹ + viscosity) *
          (∑ column : SpatialIndex, coefficientDerivative row column point direction * vector point column) -
        density point * (weight ^ 3)⁻¹ * linear row / 2 *
          (∑ first : SpatialIndex, ∑ second : SpatialIndex,
            coefficientDerivative first second point direction * vector point first * vector point second))
  rw [hquadratic, hlinearDerivative, hprincipal]
  field_simp [hweight.ne']
  ring

end

end JSPPenrose.Jang
