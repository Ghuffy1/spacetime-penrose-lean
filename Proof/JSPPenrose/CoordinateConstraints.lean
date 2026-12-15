module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith

/-!
Coordinate formulas for the geometric constraint densities in MathDB 405787.
These definitions use derivatives of the actual metric and tensor fields.
Their compatibility under changes of coordinates remains a separate obligation.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open scoped BigOperators

abbrev SpatialIndex := Fin 3
abbrev SpatialPoint := EuclideanSpace ℝ SpatialIndex
abbrev CovariantTensor := Matrix SpatialIndex SpatialIndex ℝ
abbrev TensorField := SpatialPoint → CovariantTensor

def spatialDirection (i : SpatialIndex) : SpatialPoint :=
  EuclideanSpace.single i 1

def partialDerivative (i : SpatialIndex) (f : SpatialPoint → ℝ) (x : SpatialPoint) : ℝ :=
  fderiv ℝ f x (spatialDirection i)

def coordinateChristoffel (metric : TensorField) (x : SpatialPoint)
    (a i j : SpatialIndex) : ℝ :=
  (∑ l, (metric x)⁻¹ a l *
    (partialDerivative i (fun y => metric y l j) x +
      partialDerivative j (fun y => metric y i l) x -
      partialDerivative l (fun y => metric y i j) x)) / 2

def coordinateRicci (metric : TensorField) (x : SpatialPoint)
    (i j : SpatialIndex) : ℝ :=
  (∑ a, (partialDerivative a (fun y => coordinateChristoffel metric y a i j) x -
    partialDerivative j (fun y => coordinateChristoffel metric y a i a) x)) +
  ∑ a, ∑ b,
    (coordinateChristoffel metric x a a b * coordinateChristoffel metric x b i j -
      coordinateChristoffel metric x a j b * coordinateChristoffel metric x b i a)

def coordinateScalarCurvature (metric : TensorField) (x : SpatialPoint) : ℝ :=
  ∑ i, ∑ j, (metric x)⁻¹ i j * coordinateRicci metric x i j

def tensorTrace (metric tensor : TensorField) (x : SpatialPoint) : ℝ :=
  ∑ a, ∑ b, (metric x)⁻¹ a b * tensor x a b

def tensorNormSq (metric tensor : TensorField) (x : SpatialPoint) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ d,
    (metric x)⁻¹ a c * (metric x)⁻¹ b d * tensor x a b * tensor x c d

def tensorDivergence (metric tensor : TensorField) (x : SpatialPoint)
    (i : SpatialIndex) : ℝ :=
  ∑ a, ∑ b, (metric x)⁻¹ a b *
    (partialDerivative a (fun y => tensor y b i) x -
      (∑ c, coordinateChristoffel metric x c a b * tensor x c i) -
      (∑ c, coordinateChristoffel metric x c a i * tensor x b c))

def energyDensity (metric tensor : TensorField) (x : SpatialPoint) : ℝ :=
  (coordinateScalarCurvature metric x + (tensorTrace metric tensor x) ^ 2 -
    tensorNormSq metric tensor x) / 2

def momentumDensity (metric tensor : TensorField) (x : SpatialPoint)
    (i : SpatialIndex) : ℝ :=
  tensorDivergence metric tensor x i -
    partialDerivative i (fun y => tensorTrace metric tensor y) x

def momentumNormSq (metric tensor : TensorField) (x : SpatialPoint) : ℝ :=
  ∑ a, ∑ b,
    (metric x)⁻¹ a b * momentumDensity metric tensor x a * momentumDensity metric tensor x b

def dominantEnergyAt (metric tensor : TensorField) (x : SpatialPoint) : Prop :=
  Real.sqrt (momentumNormSq metric tensor x) ≤ energyDensity metric tensor x

def zeroTensorField : TensorField := fun _ => 0

@[simp] theorem partialDerivative_const (i : SpatialIndex) (c : ℝ) (x : SpatialPoint) :
    partialDerivative i (fun _ => c) x = 0 := by
  simp [partialDerivative]

@[simp] theorem partialDerivative_neg (i : SpatialIndex) (f : SpatialPoint → ℝ)
    (x : SpatialPoint) :
    partialDerivative i (fun y => -f y) x = -partialDerivative i f x := by
  simp [partialDerivative]

@[simp] theorem tensorTrace_neg (metric tensor : TensorField) (x : SpatialPoint) :
    tensorTrace metric (fun y => -tensor y) x = -tensorTrace metric tensor x := by
  simp [tensorTrace, Finset.sum_neg_distrib]

@[simp] theorem tensorNormSq_neg (metric tensor : TensorField) (x : SpatialPoint) :
    tensorNormSq metric (fun y => -tensor y) x = tensorNormSq metric tensor x := by
  simp [tensorNormSq]

@[simp] theorem tensorDivergence_neg (metric tensor : TensorField) (x : SpatialPoint)
    (i : SpatialIndex) :
    tensorDivergence metric (fun y => -tensor y) x i = -tensorDivergence metric tensor x i := by
  unfold tensorDivergence
  conv_rhs => rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.neg_apply, partialDerivative_neg, mul_neg, Finset.sum_neg_distrib]
  ring

@[simp] theorem energyDensity_neg (metric tensor : TensorField) (x : SpatialPoint) :
    energyDensity metric (fun y => -tensor y) x = energyDensity metric tensor x := by
  simp [energyDensity]

@[simp] theorem momentumDensity_neg (metric tensor : TensorField) (x : SpatialPoint)
    (i : SpatialIndex) :
    momentumDensity metric (fun y => -tensor y) x i = -momentumDensity metric tensor x i := by
  simp [momentumDensity, sub_eq_add_neg, add_comm]

@[simp] theorem momentumNormSq_neg (metric tensor : TensorField) (x : SpatialPoint) :
    momentumNormSq metric (fun y => -tensor y) x = momentumNormSq metric tensor x := by
  simp [momentumNormSq]

theorem dominantEnergy_timeReversal (metric tensor : TensorField) (x : SpatialPoint) :
    dominantEnergyAt metric (fun y => -tensor y) x ↔ dominantEnergyAt metric tensor x := by
  simp [dominantEnergyAt]

@[simp] theorem tensorTrace_zero (metric : TensorField) (x : SpatialPoint) :
    tensorTrace metric zeroTensorField x = 0 := by
  simp [tensorTrace, zeroTensorField]

@[simp] theorem tensorNormSq_zero (metric : TensorField) (x : SpatialPoint) :
    tensorNormSq metric zeroTensorField x = 0 := by
  simp [tensorNormSq, zeroTensorField]

@[simp] theorem tensorDivergence_zero (metric : TensorField) (x : SpatialPoint)
    (i : SpatialIndex) : tensorDivergence metric zeroTensorField x i = 0 := by
  simp [tensorDivergence, zeroTensorField]

@[simp] theorem energyDensity_timeSymmetric (metric : TensorField) (x : SpatialPoint) :
    energyDensity metric zeroTensorField x = coordinateScalarCurvature metric x / 2 := by
  simp [energyDensity]

@[simp] theorem momentumDensity_timeSymmetric (metric : TensorField) (x : SpatialPoint)
    (i : SpatialIndex) : momentumDensity metric zeroTensorField x i = 0 := by
  simp [momentumDensity]

@[simp] theorem momentumNormSq_timeSymmetric (metric : TensorField) (x : SpatialPoint) :
    momentumNormSq metric zeroTensorField x = 0 := by
  simp [momentumNormSq]

theorem dominantEnergy_timeSymmetric_iff (metric : TensorField) (x : SpatialPoint) :
    dominantEnergyAt metric zeroTensorField x ↔ 0 ≤ coordinateScalarCurvature metric x := by
  simp only [dominantEnergyAt, momentumNormSq_timeSymmetric, Real.sqrt_zero,
    energyDensity_timeSymmetric]
  constructor <;> intro h <;> linarith

@[simp] theorem coordinateChristoffel_const (metric : CovariantTensor) (x : SpatialPoint)
    (a i j : SpatialIndex) : coordinateChristoffel (fun _ => metric) x a i j = 0 := by
  simp [coordinateChristoffel]

@[simp] theorem coordinateRicci_const (metric : CovariantTensor) (x : SpatialPoint)
    (i j : SpatialIndex) : coordinateRicci (fun _ => metric) x i j = 0 := by
  simp [coordinateRicci]

@[simp] theorem coordinateScalarCurvature_const (metric : CovariantTensor) (x : SpatialPoint) :
    coordinateScalarCurvature (fun _ => metric) x = 0 := by
  simp [coordinateScalarCurvature]

theorem constantMetric_zeroTensor_DEC (metric : CovariantTensor) (x : SpatialPoint) :
    dominantEnergyAt (fun _ => metric) zeroTensorField x := by
  rw [dominantEnergy_timeSymmetric_iff]
  simp

end

end JSPPenrose
