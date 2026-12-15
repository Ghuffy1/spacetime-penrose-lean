module

public import JSPPenrose.ViscousJangReflection
public import JSPPenrose.WeakH1EvenExtension

/-!
Even reflection of the scalar produces reflected gradient and flux
vectors by the same coordinate isometry. These identities are the
nonlinear algebra used for the natural Neumann weak equation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ViscousJangReflection

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Classical ContDiff RealInnerProductSpace Topology
open JSPPenrose.NeumannReflection

theorem coefficientWeight_conjugate_even (normal : SpatialIndex)
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (vector : SpatialPoint) :
    Jang.coefficientWeight (conjugateCoefficient normal coefficient) (reflection normal vector) =
      Jang.coefficientWeight coefficient vector := by
  have hvector : conjugateCoefficient normal coefficient (reflection normal vector) =
      reflection normal (coefficient vector) := by
    simp only [conjugateCoefficient_apply, reflection_involutive]
  simp only [Jang.coefficientWeight, hvector, (reflection normal).inner_map_map]

theorem weightedFlux_conjugate_even (normal : SpatialIndex) (density viscosity : ℝ)
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (vector : SpatialPoint) :
    Jang.weightedViscousCoefficientFlux density (conjugateCoefficient normal coefficient)
        viscosity (reflection normal vector) =
      reflection normal (Jang.weightedViscousCoefficientFlux density coefficient viscosity vector) := by
  have hvector : conjugateCoefficient normal coefficient (reflection normal vector) =
      reflection normal (coefficient vector) := by
    simp only [conjugateCoefficient_apply, reflection_involutive]
  simp only [Jang.weightedViscousCoefficientFlux, Jang.viscousCoefficientFlux,
    Jang.coefficientFlux, coefficientWeight_conjugate_even, hvector,
    map_smul, map_add]

theorem weightedFlux_even_reflection (normal : SpatialIndex) (density : SpatialPoint → ℝ)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (viscosity : ℝ) (derivative : SpatialIndex → SpatialPoint → ℝ)
    (point : SpatialPoint) (index : SpatialIndex) :
    Jang.weightedViscousCoefficientFlux (evenExtension normal density point)
        (reflectedCoefficient normal coefficient point) viscosity
        (WithLp.toLp 2 (fun direction => gradientExtension normal derivative direction point)) index =
      signedExtension normal (reflectionSign normal index)
        (fun other => Jang.weightedViscousCoefficientFlux (density other) (coefficient other) viscosity
          (WithLp.toLp 2 (fun direction => derivative direction other)) index) point := by
  by_cases hpoint : 0 ≤ point normal
  · simp only [evenExtension, signedExtension_of_nonneg normal _ _ hpoint,
      reflectedCoefficient, if_pos hpoint, gradientExtension]
  · have hvector : (WithLp.toLp 2 (fun direction => gradientExtension normal derivative direction point) : SpatialPoint) =
        reflection normal (WithLp.toLp 2 (fun direction => derivative direction (reflection normal point))) := by
      ext direction
      simp only [PiLp.toLp_apply, gradientExtension,
        signedExtension_of_neg normal _ _ (lt_of_not_ge hpoint), reflection_apply]
    rw [hvector]
    simp only [evenExtension, signedExtension_of_neg normal _ _ (lt_of_not_ge hpoint),
      one_mul, reflectedCoefficient, if_neg hpoint, weightedFlux_conjugate_even, reflection_apply]

end

end JSPPenrose.ViscousJangReflection
