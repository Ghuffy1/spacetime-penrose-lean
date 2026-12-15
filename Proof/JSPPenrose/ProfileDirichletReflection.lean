module

public import JSPPenrose.CoupledSpatialCoefficient
public import JSPPenrose.ViscousPrincipalReflection

/-! Odd Dirichlet reflection preserves the actual metric profile flux. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Matrix
open scoped BigOperators ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise
open NeumannReflection ViscousJangReflection

theorem conjugateMatrix_posDef (normal : SpatialIndex) (matrix : CovariantTensor)
    (hpositive : matrix.PosDef) : (conjugateMatrix normal matrix).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.IsHermitian.ext
    intro row column
    have hsymm : matrix column row = matrix row column := by
      simpa only [star_trivial] using hpositive.isHermitian.apply row column
    simp only [conjugateMatrix, star_trivial, hsymm]
    ring
  · intro vector hvector
    let changed : SpatialIndex → ℝ := fun row => reflectionSign normal row * vector row
    have hchanged : changed ≠ 0 := by
      intro hzero
      apply hvector
      funext row
      have hrow : reflectionSign normal row * vector row = 0 := congrFun hzero row
      have hsign := reflectionSign_mul_self normal row
      calc
        vector row = (reflectionSign normal row * reflectionSign normal row) * vector row := by
          rw [hsign, one_mul]
        _ = reflectionSign normal row * (reflectionSign normal row * vector row) := mul_assoc _ _ _
        _ = 0 := by rw [hrow, mul_zero]
    have h := hpositive.dotProduct_mulVec_pos hchanged
    have hquadratic : star changed ⬝ᵥ (matrix *ᵥ changed) =
        star vector ⬝ᵥ (conjugateMatrix normal matrix *ᵥ vector) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, changed, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro row _
      apply Finset.sum_congr rfl
      intro column _
      simp only [conjugateMatrix]
      ring
    rwa [hquadratic] at h

theorem rawCoordinateHeight_conjugate_odd
    (normal : SpatialIndex) (matrix : CovariantTensor)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : ℝ) (covector : SpatialPoint) :
    rawCoordinateHeight scale hscale (conjugateMatrix normal matrix) prescribed
      (-reflection normal covector) = rawCoordinateHeight scale hscale matrix prescribed covector := by
  have hquadratic : inner ℝ (-reflection normal covector)
      (Elliptic.matrixCLM (conjugateMatrix normal matrix) (-reflection normal covector)) =
        inner ℝ covector (Elliptic.matrixCLM matrix covector) := by
    simp only [matrixCLM_conjugateMatrix, conjugateCoefficient_apply, map_neg,
      reflection_involutive, inner_neg_neg, (reflection normal).inner_map_map]
  simp only [rawCoordinateHeight, hquadratic]

theorem rawCoordinateFluxWeight_conjugate_odd
    (normal : SpatialIndex) (matrix : CovariantTensor)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : ℝ) (covector : SpatialPoint) :
    rawCoordinateFluxWeight scale hscale (conjugateMatrix normal matrix) prescribed
      (-reflection normal covector) = rawCoordinateFluxWeight scale hscale matrix prescribed covector := by
  have hquadratic : inner ℝ (-reflection normal covector)
      (Elliptic.matrixCLM (conjugateMatrix normal matrix) (-reflection normal covector)) =
        inner ℝ covector (Elliptic.matrixCLM matrix covector) := by
    simp only [matrixCLM_conjugateMatrix, conjugateCoefficient_apply, map_neg,
      reflection_involutive, inner_neg_neg, (reflection normal).inner_map_map]
  simp only [rawCoordinateFluxWeight,
    rawCoordinateHeight_conjugate_odd normal matrix scale hscale prescribed covector, hquadratic]

def dirichletReflectedProfileFlux (normal : SpatialIndex)
    (scale : ℝ) (hscale : 0 < scale) (matrix : SpatialPoint → CovariantTensor)
    (density prescribed : SpatialPoint → ℝ) (viscosity : ℝ) :
    SpatialPoint → SpatialPoint → SpatialPoint :=
  metricViscousProfileFlux scale hscale
    (fun point => positiveMatrixFrame (reflectedMatrix normal matrix point))
    (evenExtension normal density) (evenExtension normal prescribed) viscosity

theorem reflectedMatrix_posDef (normal : SpatialIndex) (matrix : SpatialPoint → CovariantTensor)
    (hpositive : ∀ point, 0 ≤ point normal → (matrix point).PosDef) (point : SpatialPoint) :
    Matrix.PosDef (reflectedMatrix normal matrix point) := by
  by_cases hpoint : 0 ≤ point normal
  · have upper : reflectedMatrix normal matrix point = matrix point := by
      ext row column
      exact signedExtension_of_nonneg normal _ _ hpoint
    rw [upper]
    exact hpositive point hpoint
  · have hreflection : 0 ≤ (reflection normal point) normal := by
      rw [reflection_apply_normal]
      exact neg_nonneg.mpr (le_of_not_ge hpoint)
    have hmatrix : reflectedMatrix normal matrix point = conjugateMatrix normal (matrix (reflection normal point)) := by
      ext row column
      simp only [reflectedMatrix, signedExtension_of_neg normal _ _ (lt_of_not_ge hpoint), conjugateMatrix]
    rw [hmatrix]
    exact conjugateMatrix_posDef normal _ (hpositive _ hreflection)

theorem dirichletReflectedProfileFlux_lower
    (normal : SpatialIndex) (scale : ℝ) (hscale : 0 < scale)
    (matrix : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ)
    (viscosity : ℝ) (point covector : SpatialPoint) (hpoint : point normal < 0)
    (hpositive : (matrix (reflection normal point)).PosDef) :
    dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point
      (-reflection normal covector) =
        -reflection normal (metricViscousProfileFlux scale hscale
          (fun other => positiveMatrixFrame (matrix other)) density prescribed viscosity
          (reflection normal point) covector) := by
  have hmatrix : reflectedMatrix normal matrix point =
      conjugateMatrix normal (matrix (reflection normal point)) := by
    ext row column
    simp only [reflectedMatrix, signedExtension_of_neg normal _ _ hpoint, conjugateMatrix]
  have hnewPositive : Matrix.PosDef (reflectedMatrix normal matrix point) := by
    rw [hmatrix]
    exact conjugateMatrix_posDef normal _ hpositive
  rw [dirichletReflectedProfileFlux, positiveMatrix_viscous_flux_eq _ _ _ _ _ _ _ _ hnewPositive,
    positiveMatrix_viscous_flux_eq _ _ _ _ _ _ _ _ hpositive]
  simp only [evenExtension, signedExtension_of_neg normal _ _ hpoint, one_mul, hmatrix,
    rawCoordinateFluxWeight_conjugate_odd, matrixCLM_conjugateMatrix, conjugateCoefficient_apply,
    map_neg, reflection_involutive, map_smul, smul_neg]

theorem dirichletReflectedProfileFlux_odd_gradient
    (normal : SpatialIndex) (scale : ℝ) (hscale : 0 < scale)
    (matrix : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ)
    (viscosity : ℝ) (hpositive : ∀ point, 0 ≤ point normal → (matrix point).PosDef)
    (derivative : SpatialIndex → SpatialPoint → ℝ) (point : SpatialPoint) (index : SpatialIndex) :
    dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity point
      (WithLp.toLp 2 (fun direction => signedExtension normal (-reflectionSign normal direction)
        (derivative direction) point)) index =
      signedExtension normal (-reflectionSign normal index)
        (fun other => metricViscousProfileFlux scale hscale
          (fun location => positiveMatrixFrame (matrix location)) density prescribed viscosity other
            (WithLp.toLp 2 (fun direction => derivative direction other)) index) point := by
  by_cases hpoint : 0 ≤ point normal
  · have upper : reflectedMatrix normal matrix point = matrix point := by
      ext row column
      exact signedExtension_of_nonneg normal _ _ hpoint
    simp only [dirichletReflectedProfileFlux, metricViscousProfileFlux, evenExtension, upper,
      signedExtension_of_nonneg normal _ _ hpoint]
  · have hnegative : point normal < 0 := lt_of_not_ge hpoint
    have hreflection : 0 ≤ (reflection normal point) normal := by
      rw [reflection_apply_normal]
      linarith
    have hvector : (WithLp.toLp 2 (fun direction => signedExtension normal (-reflectionSign normal direction)
        (derivative direction) point) : SpatialPoint) =
          -reflection normal (WithLp.toLp 2 (fun direction => derivative direction (reflection normal point))) := by
      ext direction
      simp only [PiLp.toLp_apply, signedExtension_of_neg normal _ _ hnegative, PiLp.neg_apply,
        reflection_apply, neg_mul]
    rw [hvector, dirichletReflectedProfileFlux_lower normal scale hscale matrix density prescribed viscosity
      point _ hnegative (hpositive _ hreflection)]
    simp only [PiLp.neg_apply, reflection_apply, signedExtension_of_neg normal _ _ hnegative, neg_mul]

end

end JSPPenrose.CoupledWarp
