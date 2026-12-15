module

public import JSPPenrose.ViscousJangEvenFlux
public import JSPPenrose.WeakViscousGradientEquation
public import JSPPenrose.ReflectedViscousCoefficients

/-!
Reflection covariance of the actual nonlinear principal coefficient and
its explicit spatial derivative term. Tangential differentiation leaves
the spatial direction unchanged and reflects the resulting flux vector.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ViscousJangReflection

noncomputable section

open Matrix
open scoped BigOperators RealInnerProductSpace Matrix.Norms.Elementwise
open JSPPenrose.NeumannReflection

theorem coefficientPrincipal_conjugate_even (normal : SpatialIndex)
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (vector : SpatialPoint) :
    Jang.coefficientPrincipal (conjugateCoefficient normal coefficient) (reflection normal vector) =
      conjugateCoefficient normal (Jang.coefficientPrincipal coefficient vector) := by
  ext direction
  have hlinear : conjugateCoefficient normal coefficient (reflection normal vector) =
      reflection normal (coefficient vector) := by
    rw [conjugateCoefficient_apply, reflection_involutive]
  have hinner : inner ℝ (reflection normal (coefficient vector)) direction =
      inner ℝ (coefficient vector) (reflection normal direction) := by
    calc
      _ = inner ℝ (reflection normal (coefficient vector))
          (reflection normal (reflection normal direction)) := by rw [reflection_involutive]
      _ = _ := (reflection normal).inner_map_map _ _
  simp only [Jang.coefficientPrincipal, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, coefficientWeight_conjugate_even, hlinear,
    conjugateCoefficient_apply, hinner, map_sub, map_smul]

theorem weightedPrincipal_conjugate_even (normal : SpatialIndex) (density viscosity : ℝ)
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (vector : SpatialPoint) :
    density • (Jang.coefficientPrincipal (conjugateCoefficient normal coefficient)
      (reflection normal vector) + viscosity • conjugateCoefficient normal coefficient) =
      conjugateCoefficient normal
        (density • (Jang.coefficientPrincipal coefficient vector + viscosity • coefficient)) := by
  rw [coefficientPrincipal_conjugate_even]
  ext direction
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    conjugateCoefficient_apply, map_add, map_smul]

def conjugateMatrix (normal : SpatialIndex) (matrix : CovariantTensor) : CovariantTensor :=
  fun row column => reflectionSign normal row * reflectionSign normal column * matrix row column

theorem matrixCLM_conjugateMatrix (normal : SpatialIndex) (matrix : CovariantTensor) :
    Elliptic.matrixCLM (conjugateMatrix normal matrix) =
      conjugateCoefficient normal (Elliptic.matrixCLM matrix) := by
  ext vector row
  simp only [Elliptic.matrixCLM_apply, conjugateMatrix, conjugateCoefficient_apply,
    reflection_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro column _
  ring

theorem coordinateViscousPrincipal_conjugate (normal : SpatialIndex)
    (density viscosity : ℝ) (matrix : CovariantTensor) (vector : SpatialPoint) :
    Jang.coordinateViscousPrincipal density (conjugateMatrix normal matrix)
      (reflection normal vector) viscosity =
      conjugateCoefficient normal (Jang.coordinateViscousPrincipal density matrix vector viscosity) := by
  unfold Jang.coordinateViscousPrincipal
  rw [matrixCLM_conjugateMatrix]
  exact weightedPrincipal_conjugate_even normal density viscosity (Elliptic.matrixCLM matrix) vector

theorem coordinateSpatialFluxDerivative_conjugate
    (normal : SpatialIndex) (density viscosity : ℝ) (matrix : CovariantTensor)
    (densityDerivative : SpatialPoint →L[ℝ] ℝ)
    (matrixDerivative : SpatialIndex → SpatialIndex → SpatialPoint →L[ℝ] ℝ)
    (vector direction : SpatialPoint) (row : SpatialIndex) :
    Jang.coordinateSpatialFluxDerivative density (conjugateMatrix normal matrix)
      (reflection normal vector) densityDerivative
      (fun first second => (reflectionSign normal first * reflectionSign normal second) •
        matrixDerivative first second) viscosity direction row =
      reflectionSign normal row *
        Jang.coordinateSpatialFluxDerivative density matrix vector
          densityDerivative matrixDerivative viscosity direction row := by
  have hlinear : Elliptic.matrixCLM (conjugateMatrix normal matrix) (reflection normal vector) =
      reflection normal (Elliptic.matrixCLM matrix vector) := by
    rw [matrixCLM_conjugateMatrix, conjugateCoefficient_apply, reflection_involutive]
  have hweight : Jang.coefficientWeight (Elliptic.matrixCLM (conjugateMatrix normal matrix))
      (reflection normal vector) = Jang.coefficientWeight (Elliptic.matrixCLM matrix) vector := by
    rw [matrixCLM_conjugateMatrix, coefficientWeight_conjugate_even]
  have hfirst : (∑ column : SpatialIndex,
      (reflectionSign normal row * reflectionSign normal column) *
        matrixDerivative row column direction * (reflectionSign normal column * vector column)) =
      reflectionSign normal row * ∑ column : SpatialIndex,
        matrixDerivative row column direction * vector column := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro column _
    calc
      reflectionSign normal row * reflectionSign normal column * matrixDerivative row column direction *
          (reflectionSign normal column * vector column) =
        reflectionSign normal row * (reflectionSign normal column * reflectionSign normal column) *
          (matrixDerivative row column direction * vector column) := by ring
      _ = _ := by rw [reflectionSign_mul_self, mul_one]
  have hsecond : (∑ first : SpatialIndex, ∑ second : SpatialIndex,
      (reflectionSign normal first * reflectionSign normal second) *
        matrixDerivative first second direction * (reflectionSign normal first * vector first) *
        (reflectionSign normal second * vector second)) =
      ∑ first : SpatialIndex, ∑ second : SpatialIndex,
        matrixDerivative first second direction * vector first * vector second := by
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    calc
      reflectionSign normal first * reflectionSign normal second * matrixDerivative first second direction *
          (reflectionSign normal first * vector first) * (reflectionSign normal second * vector second) =
        (reflectionSign normal first * reflectionSign normal first) *
          (reflectionSign normal second * reflectionSign normal second) *
          (matrixDerivative first second direction * vector first * vector second) := by ring
      _ = _ := by rw [reflectionSign_mul_self, reflectionSign_mul_self, one_mul, one_mul]
  simp only [Jang.coordinateSpatialFluxDerivative, ContinuousLinearMap.smul_apply,
    smul_eq_mul, hweight, hlinear, reflection_apply]
  rw [hfirst, hsecond]
  ring

theorem coordinateSpatialFluxVector_conjugate
    (normal : SpatialIndex) (density viscosity : ℝ) (matrix : CovariantTensor)
    (densityDerivative : SpatialPoint →L[ℝ] ℝ)
    (matrixDerivative : SpatialIndex → SpatialIndex → SpatialPoint →L[ℝ] ℝ)
    (vector : SpatialPoint) (direction : SpatialIndex) :
    Jang.coordinateSpatialFluxVector density (conjugateMatrix normal matrix)
      (reflection normal vector) densityDerivative
      (fun first second => (reflectionSign normal first * reflectionSign normal second) •
        matrixDerivative first second) viscosity direction =
      reflection normal (Jang.coordinateSpatialFluxVector density matrix vector
        densityDerivative matrixDerivative viscosity direction) := by
  ext row
  simpa only [Jang.coordinateSpatialFluxVector, PiLp.toLp_apply, reflection_apply] using
    coordinateSpatialFluxDerivative_conjugate normal density viscosity matrix
      densityDerivative matrixDerivative vector (EuclideanSpace.single direction 1) row

theorem linearizedForcing_conjugate_tangent
    (normal direction : SpatialIndex) (hdirection : direction ≠ normal)
    (density viscosity source : ℝ) (matrix : CovariantTensor)
    (densityDerivative : SpatialPoint →L[ℝ] ℝ)
    (matrixDerivative : SpatialIndex → SpatialIndex → SpatialPoint →L[ℝ] ℝ)
    (vector : SpatialPoint) :
    -(Jang.coordinateSpatialFluxVector density (conjugateMatrix normal matrix)
        (reflection normal vector) densityDerivative
        (fun first second => (reflectionSign normal first * reflectionSign normal second) •
          matrixDerivative first second) viscosity direction +
      source • EuclideanSpace.single direction 1) =
      reflection normal (-(Jang.coordinateSpatialFluxVector density matrix vector
        densityDerivative matrixDerivative viscosity direction +
        source • EuclideanSpace.single direction 1)) := by
  have hdirectionFixed : reflection normal (EuclideanSpace.single direction (1 : ℝ)) =
      EuclideanSpace.single direction 1 := by
    ext index
    by_cases hindex : index = direction
    · subst index
      simp [reflection_apply, reflectionSign, hdirection]
    · simp [reflection_apply, PiLp.single_apply, hindex]
  rw [coordinateSpatialFluxVector_conjugate]
  simp only [map_neg, map_add, map_smul, hdirectionFixed]

end

end JSPPenrose.ViscousJangReflection
