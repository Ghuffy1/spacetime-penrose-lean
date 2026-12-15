module

public import JSPPenrose.ProfileDirichletReflection
public import JSPPenrose.MetricProfilePrincipal

/-! The actual slope derivative respects Dirichlet reflection and the adapted normal face. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace
open NeumannReflection ViscousJangReflection

theorem metricProfileSlopeDerivative_dirichlet_covariance
    (normal : SpatialIndex) (scale : ℝ) (hscale : 0 < scale)
    (matrix : CovariantTensor) (hpositive : matrix.PosDef)
    (density prescribed viscosity : ℝ) (slope : SpatialPoint) :
    metricProfileSlopeDerivative scale hscale
      (fun _ => positiveMatrixFrame (conjugateMatrix normal matrix))
      (fun _ => density) (fun _ => prescribed) viscosity 0 (-reflection normal slope) =
        conjugateCoefficient normal (metricProfileSlopeDerivative scale hscale
          (fun _ => positiveMatrixFrame matrix) (fun _ => density) (fun _ => prescribed) viscosity 0 slope) := by
  let original := metricViscousProfileFlux scale hscale (fun _ => positiveMatrixFrame matrix)
    (fun _ => density) (fun _ => prescribed) viscosity (0 : SpatialPoint)
  let conjugated := metricViscousProfileFlux scale hscale
    (fun _ => positiveMatrixFrame (conjugateMatrix normal matrix))
    (fun _ => density) (fun _ => prescribed) viscosity (0 : SpatialPoint)
  let reflected : SpatialPoint →L[ℝ] SpatialPoint :=
    (reflection normal).toContinuousLinearEquiv.toContinuousLinearMap
  have hnegative : HasFDerivAt (fun vector : SpatialPoint => -reflection normal vector)
      (-reflected) slope := reflected.hasFDerivAt.neg
  have hfirst := (hasFDerivAt_metricViscousProfileFlux scale hscale
    (fun _ => positiveMatrixFrame (conjugateMatrix normal matrix))
    (fun _ => density) (fun _ => prescribed) viscosity 0 (-reflection normal slope)).comp slope hnegative
  have hsecond := (reflected.hasFDerivAt.comp slope
    (hasFDerivAt_metricViscousProfileFlux scale hscale (fun _ => positiveMatrixFrame matrix)
      (fun _ => density) (fun _ => prescribed) viscosity 0 slope)).neg
  have hequal : (fun vector => conjugated (-reflection normal vector)) =
      fun vector => -reflection normal (original vector) := by
    funext vector
    dsimp only [conjugated, original]
    rw [positiveMatrix_viscous_flux_eq _ _ _ _ _ _ _ _ (conjugateMatrix_posDef normal matrix hpositive),
      positiveMatrix_viscous_flux_eq _ _ _ _ _ _ _ _ hpositive]
    simp only [rawCoordinateFluxWeight_conjugate_odd, matrixCLM_conjugateMatrix,
      conjugateCoefficient_apply, map_neg, reflection_involutive, smul_neg, map_smul]
  change HasFDerivAt (fun vector => conjugated (-reflection normal vector)) _ slope at hfirst
  change HasFDerivAt (fun vector => -reflection normal (original vector)) _ slope at hsecond
  rw [hequal] at hfirst
  have hderivative := hfirst.unique hsecond
  ext vector : 1
  have h := congrArg (fun derivative : SpatialPoint →L[ℝ] SpatialPoint =>
    derivative (reflection normal vector)) hderivative
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    reflected, map_neg, reflection_involutive, neg_neg, conjugateCoefficient_apply] using
      congrArg Neg.neg h

theorem metricProfileSlopeDerivative_mixed_zero
    (normal : SpatialIndex) (scale : ℝ) (hscale : 0 < scale)
    (matrix : CovariantTensor) (hpositive : matrix.PosDef)
    (density prescribed viscosity : ℝ) (slope : SpatialPoint)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) → matrix row column = 0)
    (hslope : slope = -reflection normal slope)
    (row column : SpatialIndex) (hmixedIndex : ¬(row = normal ↔ column = normal)) :
    (metricProfileSlopeDerivative scale hscale (fun _ => positiveMatrixFrame matrix)
      (fun _ => density) (fun _ => prescribed) viscosity 0 slope (spatialDirection column)) row = 0 := by
  have hmatrix : conjugateMatrix normal matrix = matrix := by
    ext first second
    by_cases hfirst : first = normal <;> by_cases hsecond : second = normal
    · simp only [conjugateMatrix, reflectionSign, if_pos hfirst, if_pos hsecond,
        neg_mul_neg, one_mul, mul_one]
    · simp only [conjugateMatrix,
        hmixed first second (by simp [hfirst, hsecond]), mul_zero]
    · simp only [conjugateMatrix,
        hmixed first second (by simp [hfirst, hsecond]), mul_zero]
    · simp only [conjugateMatrix, reflectionSign, if_neg hfirst, if_neg hsecond, one_mul]
  let principal := metricProfileSlopeDerivative scale hscale (fun _ => positiveMatrixFrame matrix)
    (fun _ => density) (fun _ => prescribed) viscosity 0 slope
  have hconjugate := metricProfileSlopeDerivative_dirichlet_covariance normal scale hscale matrix
    hpositive density prescribed viscosity slope
  have hconjugate' : metricProfileSlopeDerivative scale hscale (fun _ => positiveMatrixFrame matrix)
      (fun _ => density) (fun _ => prescribed) viscosity 0 slope =
        conjugateCoefficient normal (metricProfileSlopeDerivative scale hscale
          (fun _ => positiveMatrixFrame matrix) (fun _ => density) (fun _ => prescribed) viscosity 0 slope) := by
    simpa only [hmatrix, ← hslope] using hconjugate
  change principal = conjugateCoefficient normal principal at hconjugate'
  have hbasis : reflection normal (spatialDirection column) =
      reflectionSign normal column • spatialDirection column := by
    ext index
    by_cases hindex : index = column
    · subst index
      simp only [spatialDirection, reflection_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, if_pos rfl]
    · simp only [spatialDirection, reflection_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, if_neg hindex, mul_zero]
  have hevaluation := congrArg (fun coefficient : SpatialPoint →L[ℝ] SpatialPoint =>
    (coefficient (spatialDirection column)) row) hconjugate'
  simp only [conjugateCoefficient_apply, hbasis, map_smul, PiLp.smul_apply,
    smul_eq_mul, reflection_apply] at hevaluation
  change principal (spatialDirection column) row = 0
  by_cases hrow : row = normal
  · have hcolumn : column ≠ normal := fun hcolumn => hmixedIndex (by simp [hrow, hcolumn])
    simp only [reflectionSign, if_pos hrow, if_neg hcolumn, one_mul, neg_one_mul] at hevaluation
    linarith
  · have hcolumn : column = normal := by
      by_contra hcolumn
      exact hmixedIndex (by simp [hrow, hcolumn])
    simp only [reflectionSign, if_neg hrow, if_pos hcolumn, one_mul, neg_one_mul] at hevaluation
    linarith

theorem dirichlet_reflected_profile_slope_derivative
    (normal : SpatialIndex) (scale : ℝ) (hscale : 0 < scale)
    (matrix : TensorField) (density prescribed : SpatialPoint → ℝ) (viscosity : ℝ)
    (scalar : SpatialPoint → ℝ) {point : SpatialPoint} (hpoint : point normal < 0)
    (hpositive : (matrix (reflection normal point)).PosDef)
    (hgradient : gradient scalar point = -reflection normal (gradient scalar (reflection normal point))) :
    fderiv ℝ (dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point)
      (gradient scalar point) =
        conjugateCoefficient normal (metricProfileSlopeDerivative scale hscale
          (fun other => positiveMatrixFrame (matrix other)) density prescribed viscosity
          (reflection normal point) (gradient scalar (reflection normal point))) := by
  unfold dirichletReflectedProfileFlux
  rw [(hasFDerivAt_metricViscousProfileFlux scale hscale
    (fun other => positiveMatrixFrame (reflectedMatrix normal matrix other))
    (evenExtension normal density) (evenExtension normal prescribed) viscosity point
    (gradient scalar point)).fderiv, hgradient]
  have hmatrix : reflectedMatrix normal matrix point = conjugateMatrix normal (matrix (reflection normal point)) := by
    ext row column
    simp only [reflectedMatrix, signedExtension_of_neg normal _ _ hpoint, conjugateMatrix]
  simpa only [metricProfileSlopeDerivative, evenExtension,
    signedExtension_of_neg normal _ _ hpoint, one_mul, hmatrix] using!
      metricProfileSlopeDerivative_dirichlet_covariance normal scale hscale
        (matrix (reflection normal point)) hpositive (density (reflection normal point))
        (prescribed (reflection normal point)) viscosity (gradient scalar (reflection normal point))

end

end JSPPenrose.CoupledWarp
