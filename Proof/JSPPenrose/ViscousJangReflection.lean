module

public import JSPPenrose.CoordinateJangFluxL2
public import JSPPenrose.ArtificialDirichletWeakSolution
public import JSPPenrose.ReflectedCoefficientRegularity

/-!
The viscous Jang flux is equivariant under the actual coordinate
reflection. Odd reflection of the scalar gives the corresponding
signed reflected gradient and flux. The coefficient is conjugated
by the same linear isometry.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ViscousJangReflection

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff RealInnerProductSpace Topology
open NeumannReflection

def conjugateCoefficient (normal : SpatialIndex) (coefficient : SpatialPoint →L[ℝ] SpatialPoint) :
    SpatialPoint →L[ℝ] SpatialPoint :=
  (reflection normal).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (coefficient.comp (reflection normal).toContinuousLinearEquiv.toContinuousLinearMap)

theorem conjugateCoefficient_apply (normal : SpatialIndex)
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (vector : SpatialPoint) :
    conjugateCoefficient normal coefficient vector =
      reflection normal (coefficient (reflection normal vector)) := rfl

theorem coefficientWeight_conjugate (normal : SpatialIndex)
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (vector : SpatialPoint) :
    Jang.coefficientWeight (conjugateCoefficient normal coefficient) (-(reflection normal vector)) =
      Jang.coefficientWeight coefficient vector := by
  have hvector : conjugateCoefficient normal coefficient (-(reflection normal vector)) =
      -(reflection normal (coefficient vector)) := by
    simp only [conjugateCoefficient_apply, map_neg, reflection_involutive]
  simp only [Jang.coefficientWeight, hvector, inner_neg_neg,
    (reflection normal).inner_map_map]

theorem weightedFlux_conjugate (normal : SpatialIndex) (density viscosity : ℝ)
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (vector : SpatialPoint) :
    Jang.weightedViscousCoefficientFlux density (conjugateCoefficient normal coefficient)
        viscosity (-(reflection normal vector)) =
      -(reflection normal (Jang.weightedViscousCoefficientFlux density coefficient viscosity vector)) := by
  have hvector : conjugateCoefficient normal coefficient (-(reflection normal vector)) =
      -(reflection normal (coefficient vector)) := by
    simp only [conjugateCoefficient_apply, map_neg, reflection_involutive]
  simp only [Jang.weightedViscousCoefficientFlux, Jang.viscousCoefficientFlux,
    Jang.coefficientFlux, coefficientWeight_conjugate, hvector, map_smul, map_add,
    smul_add, smul_neg, neg_add_rev, neg_neg, add_comm]

theorem conjugateCoefficient_symmetric (normal : SpatialIndex)
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (hsymmetric : coefficient.IsSymmetric) :
    (conjugateCoefficient normal coefficient).IsSymmetric := by
  intro first second
  have hfirst : inner ℝ (conjugateCoefficient normal coefficient first) second =
      inner ℝ (coefficient (reflection normal first)) (reflection normal second) := by
    calc
      _ = inner ℝ (reflection normal (coefficient (reflection normal first)))
          (reflection normal (reflection normal second)) := by
        rw [conjugateCoefficient_apply, reflection_involutive]
      _ = _ := (reflection normal).inner_map_map _ _
  have hsecond : inner ℝ first (conjugateCoefficient normal coefficient second) =
      inner ℝ (reflection normal first) (coefficient (reflection normal second)) := by
    calc
      _ = inner ℝ (reflection normal (reflection normal first))
          (reflection normal (coefficient (reflection normal second))) := by
        rw [conjugateCoefficient_apply, reflection_involutive]
      _ = _ := (reflection normal).inner_map_map _ _
  change inner ℝ (conjugateCoefficient normal coefficient first) second = inner ℝ first (conjugateCoefficient normal coefficient second)
  rw [hfirst, hsecond]
  exact hsymmetric _ _

theorem conjugateCoefficient_coercive (normal : SpatialIndex)
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (ellipticity : ℝ)
    (hcoercive : ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient vector) vector)
    (vector : SpatialPoint) :
    ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (conjugateCoefficient normal coefficient vector) vector := by
  have hinner : inner ℝ (conjugateCoefficient normal coefficient vector) vector =
      inner ℝ (coefficient (reflection normal vector)) (reflection normal vector) := by
    calc
      _ = inner ℝ (reflection normal (coefficient (reflection normal vector)))
          (reflection normal (reflection normal vector)) := by
        rw [conjugateCoefficient_apply, reflection_involutive]
      _ = _ := (reflection normal).inner_map_map _ _
  rw [hinner]
  simpa only [(reflection normal).norm_map] using hcoercive (reflection normal vector)

def reflectedCoefficient (normal : SpatialIndex)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (point : SpatialPoint) :
    SpatialPoint →L[ℝ] SpatialPoint :=
  if 0 ≤ point normal then coefficient point
  else conjugateCoefficient normal (coefficient (reflection normal point))

def oddVector (normal : SpatialIndex) (vector : SpatialPoint → SpatialPoint) (point : SpatialPoint) :
    SpatialPoint :=
  if 0 ≤ point normal then vector point else -(reflection normal (vector (reflection normal point)))

theorem oddVector_apply (normal : SpatialIndex) (vector : SpatialPoint → SpatialPoint)
    (point : SpatialPoint) (index : SpatialIndex) :
    oddVector normal vector point index = signedExtension normal (-reflectionSign normal index)
      (fun other => vector other index) point := by
  by_cases hpoint : 0 ≤ point normal
  · simp only [oddVector, if_pos hpoint, signedExtension_of_nonneg normal _ _ hpoint]
  · simp only [oddVector, if_neg hpoint, signedExtension_of_neg normal _ _ (lt_of_not_ge hpoint),
      PiLp.neg_apply, reflection_apply, neg_mul]

theorem weightedFlux_reflection (normal : SpatialIndex) (density : SpatialPoint → ℝ)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (viscosity : ℝ) (vector : SpatialPoint → SpatialPoint) (point : SpatialPoint) :
    Jang.weightedViscousCoefficientFlux (evenExtension normal density point)
        (reflectedCoefficient normal coefficient point) viscosity (oddVector normal vector point) =
      oddVector normal (fun other =>
        Jang.weightedViscousCoefficientFlux (density other) (coefficient other) viscosity (vector other)) point := by
  by_cases hpoint : 0 ≤ point normal
  · simp only [evenExtension, signedExtension_of_nonneg normal _ _ hpoint,
      reflectedCoefficient, oddVector, if_pos hpoint]
  · simp only [evenExtension, signedExtension_of_neg normal _ _ (lt_of_not_ge hpoint), one_mul,
      reflectedCoefficient, oddVector, if_neg hpoint]
    exact weightedFlux_conjugate normal _ _ _ _

end

end JSPPenrose.ViscousJangReflection
