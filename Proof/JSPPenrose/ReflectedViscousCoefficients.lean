module

public import JSPPenrose.ViscousJangReflection
public import JSPPenrose.NonlinearFluxDifference
public import JSPPenrose.EllipticCoordinateOperator
public import EllipticPdes.Form.DivFormEuclidean

/-!
The actual reflected inverse metric and density satisfy the structural
bounds used in the nonlinear H2 estimate. Mixed normal entries vanish
at the flat face, and their odd extensions retain Lipschitz control.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ViscousJangReflection

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Classical ContDiff RealInnerProductSpace Topology Matrix.Norms.Elementwise
open NeumannReflection

theorem reflectedCoefficient_eq_matrix (normal : SpatialIndex)
    (matrix : SpatialPoint → CovariantTensor) (point : SpatialPoint) :
    reflectedCoefficient normal (fun other => Elliptic.matrixCLM (matrix other)) point =
      Elliptic.matrixCLM (reflectedMatrix normal matrix point) := by
  ext vector index
  by_cases hpoint : 0 ≤ point normal
  · simp only [reflectedCoefficient, if_pos hpoint, Elliptic.matrixCLM_apply,
      reflectedMatrix, signedExtension_of_nonneg normal _ _ hpoint]
  · rw [reflectedCoefficient, if_neg hpoint]
    change reflection normal (Elliptic.matrixCLM (matrix (reflection normal point))
        (reflection normal vector)) index = _
    simp only [reflection_apply, Elliptic.matrixCLM_apply, reflectedMatrix,
      signedExtension_of_neg normal _ _ (lt_of_not_ge hpoint), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro column _
    ring

theorem reflectedCoefficient_norm_bound (normal : SpatialIndex)
    (matrix : SpatialPoint → CovariantTensor) (bound : ℝ) (hbound : 0 ≤ bound)
    (hentries : ∀ point, 0 ≤ point normal → ∀ row column, |matrix point row column| ≤ bound)
    (point : SpatialPoint) :
    ‖reflectedCoefficient normal (fun other => Elliptic.matrixCLM (matrix other)) point‖ ≤ 3 * bound := by
  rw [reflectedCoefficient_eq_matrix]
  exact EllipticPdes.DivForm.norm_toEuclideanCLM_le hbound
    (reflectedMatrix_abs_le normal matrix bound hentries point)

theorem reflectedCoefficient_norm_difference (normal : SpatialIndex)
    (matrix : SpatialPoint → CovariantTensor) (constant : ℝ) (hconstant : 0 ≤ constant)
    (hlipschitz : ∀ row column, ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |matrix first row column - matrix second row column| ≤ constant * ‖first - second‖)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point, point normal = 0 → matrix point row column = 0)
    (first second : SpatialPoint) :
    ‖reflectedCoefficient normal (fun other => Elliptic.matrixCLM (matrix other)) first -
        reflectedCoefficient normal (fun other => Elliptic.matrixCLM (matrix other)) second‖ ≤
      (3 * constant) * ‖first - second‖ := by
  rw [reflectedCoefficient_eq_matrix, reflectedCoefficient_eq_matrix]
  have hlinear : Elliptic.matrixCLM (reflectedMatrix normal matrix first) -
      Elliptic.matrixCLM (reflectedMatrix normal matrix second) =
      Elliptic.matrixCLM (reflectedMatrix normal matrix first - reflectedMatrix normal matrix second) := by
    exact (map_sub (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)) _ _).symm
  rw [hlinear]
  have hbound := EllipticPdes.DivForm.norm_toEuclideanCLM_le
    (mul_nonneg hconstant (norm_nonneg (first - second)))
    (M := reflectedMatrix normal matrix first - reflectedMatrix normal matrix second)
    (fun row column => reflectedMatrix_entry_lipschitz normal matrix constant hconstant
      hlipschitz hmixed row column first second)
  exact hbound.trans_eq (by ring)

theorem reflectedCoefficient_continuous (normal : SpatialIndex)
    (matrix : SpatialPoint → CovariantTensor) (constant : ℝ) (hconstant : 0 ≤ constant)
    (hlipschitz : ∀ row column, ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |matrix first row column - matrix second row column| ≤ constant * ‖first - second‖)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point, point normal = 0 → matrix point row column = 0) :
    Continuous (reflectedCoefficient normal (fun other => Elliptic.matrixCLM (matrix other))) := by
  have hlip : LipschitzWith (NNReal.mk (3 * constant) (by positivity))
      (reflectedCoefficient normal (fun other => Elliptic.matrixCLM (matrix other))) := by
    apply LipschitzWith.of_dist_le_mul
    intro first second
    rw [dist_eq_norm,dist_eq_norm]
    convert! reflectedCoefficient_norm_difference normal matrix constant hconstant hlipschitz hmixed first second using 1
  exact hlip.continuous

theorem reflectedCoefficient_symmetric (normal : SpatialIndex)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (hsymmetric : ∀ point, 0 ≤ point normal → (coefficient point).IsSymmetric)
    (point : SpatialPoint) : (reflectedCoefficient normal coefficient point).IsSymmetric := by
  by_cases hpoint : 0 ≤ point normal
  · simpa only [reflectedCoefficient, if_pos hpoint] using hsymmetric point hpoint
  · have hreflect : 0 ≤ (reflection normal point) normal := by
      rw [reflection_apply_normal]
      exact neg_nonneg.mpr (le_of_not_ge hpoint)
    simpa only [reflectedCoefficient, if_neg hpoint] using
      conjugateCoefficient_symmetric normal (coefficient (reflection normal point))
        (hsymmetric _ hreflect)

theorem reflectedCoefficient_coercive (normal : SpatialIndex)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (ellipticity : ℝ)
    (hcoercive : ∀ point, 0 ≤ point normal → ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector)
    (point vector : SpatialPoint) :
    ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (reflectedCoefficient normal coefficient point vector) vector := by
  by_cases hpoint : 0 ≤ point normal
  · simpa only [reflectedCoefficient, if_pos hpoint] using hcoercive point hpoint vector
  · have hreflect : 0 ≤ (reflection normal point) normal := by
      rw [reflection_apply_normal]
      exact neg_nonneg.mpr (le_of_not_ge hpoint)
    simpa only [reflectedCoefficient, if_neg hpoint] using
      conjugateCoefficient_coercive normal (coefficient (reflection normal point)) ellipticity
        (hcoercive _ hreflect) vector

theorem reflectedDensity_bounds (normal : SpatialIndex) (density : SpatialPoint → ℝ)
    (lower upper : ℝ)
    (hlower : ∀ point, 0 ≤ point normal → lower ≤ density point)
    (hupper : ∀ point, 0 ≤ point normal → |density point| ≤ upper)
    (point : SpatialPoint) :
    lower ≤ evenExtension normal density point ∧ |evenExtension normal density point| ≤ upper := by
  by_cases hpoint : 0 ≤ point normal
  · simpa only [evenExtension, signedExtension_of_nonneg normal _ _ hpoint] using
      And.intro (hlower point hpoint) (hupper point hpoint)
  · have hreflect : 0 ≤ (reflection normal point) normal := by
      rw [reflection_apply_normal]
      exact neg_nonneg.mpr (le_of_not_ge hpoint)
    simpa only [evenExtension, signedExtension_of_neg normal _ _ (lt_of_not_ge hpoint), one_mul] using
      And.intro (hlower _ hreflect) (hupper _ hreflect)

theorem reflected_viscous_flux_bounds (normal : SpatialIndex)
    (matrix : SpatialPoint → CovariantTensor) (density : SpatialPoint → ℝ)
    (ellipticity lower upper bound matrixLip densityLip viscosity : ℝ)
    (hellipticity : 0 < ellipticity) (hlower : 0 < lower) (hupper : 0 ≤ upper)
    (hbound : 0 ≤ bound) (hmatrixLip : 0 ≤ matrixLip) (hdensityLip : 0 ≤ densityLip)
    (hviscosity : 0 < viscosity)
    (hsymmetric : ∀ point, 0 ≤ point normal → (Elliptic.matrixCLM (matrix point)).IsSymmetric)
    (hcoercive : ∀ point, 0 ≤ point normal → ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (Elliptic.matrixCLM (matrix point) vector) vector)
    (hentries : ∀ point, 0 ≤ point normal → ∀ row column, |matrix point row column| ≤ bound)
    (hmatrix : ∀ row column, ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |matrix first row column - matrix second row column| ≤ matrixLip * ‖first - second‖)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point, point normal = 0 → matrix point row column = 0)
    (hdensityLower : ∀ point, 0 ≤ point normal → lower ≤ density point)
    (hdensityUpper : ∀ point, 0 ≤ point normal → |density point| ≤ upper)
    (hdensity : ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |density first - density second| ≤ densityLip * ‖first - second‖) :
    let coefficient := reflectedCoefficient normal (fun point => Elliptic.matrixCLM (matrix point))
    let weight := evenExtension normal density
    let flux := fun point vector => Jang.weightedViscousCoefficientFlux (weight point) (coefficient point) viscosity vector
    ∃ monotonicity > (0 : ℝ), ∃ vectorLip ≥ (0 : ℝ), ∃ spatialLip ≥ (0 : ℝ),
      (∀ point first second, monotonicity * ‖first - second‖ ^ 2 ≤
        inner ℝ (flux point first - flux point second) (first - second)) ∧
      (∀ point first second, ‖flux point first - flux point second‖ ≤ vectorLip * ‖first - second‖) ∧
      (∀ first second vector, ‖flux first vector - flux second vector‖ ≤ spatialLip * ‖first - second‖ * ‖vector‖) := by
  let coefficient := reflectedCoefficient normal (fun point => Elliptic.matrixCLM (matrix point))
  let weight := evenExtension normal density
  let coefficientBound := 3 * bound
  let coefficientLip := 3 * matrixLip
  let vectorLip := upper * (coefficientBound + coefficientBound ^ 2 / ellipticity + |viscosity| * coefficientBound)
  let spatialLip := upper * (1 + coefficientBound / ellipticity + |viscosity|) * coefficientLip +
    densityLip * (1 + |viscosity|) * coefficientBound
  have hcoefBound : 0 ≤ coefficientBound := by dsimp only [coefficientBound]; positivity
  have hcoefLip : 0 ≤ coefficientLip := by dsimp only [coefficientLip]; positivity
  have hcoefNorm : ∀ point, ‖coefficient point‖ ≤ coefficientBound :=
    reflectedCoefficient_norm_bound normal matrix bound hbound hentries
  have hcoefDifference : ∀ first second, ‖coefficient first - coefficient second‖ ≤
      coefficientLip * ‖first - second‖ :=
    reflectedCoefficient_norm_difference normal matrix matrixLip hmatrixLip hmatrix hmixed
  have hcoefCoercive := reflectedCoefficient_coercive normal
    (fun point => Elliptic.matrixCLM (matrix point)) ellipticity hcoercive
  have hcoefSymmetric := reflectedCoefficient_symmetric normal
    (fun point => Elliptic.matrixCLM (matrix point)) hsymmetric
  have hweightBounds := reflectedDensity_bounds normal density lower upper hdensityLower hdensityUpper
  have hweightDifference := evenExtension_lipschitz normal density densityLip hdensityLip hdensity
  refine ⟨lower * viscosity * ellipticity, by positivity, vectorLip, by dsimp only [vectorLip]; positivity,
    spatialLip, by dsimp only [spatialLip]; positivity, ?_, ?_, ?_⟩
  · intro point first second
    have h := Jang.weightedViscousCoefficientFlux_monotone (weight point)
      (hlower.le.trans (hweightBounds point).1) (coefficient point) (hcoefSymmetric point)
      ellipticity hellipticity (hcoefCoercive point) viscosity hviscosity.le first second
    have hlowerBound := mul_le_mul_of_nonneg_right (hweightBounds point).1
      (mul_nonneg (mul_nonneg hviscosity.le hellipticity.le) (sq_nonneg ‖first - second‖))
    nlinarith [hlowerBound]
  · intro point first second
    have h := NonlinearEvans.weighted_viscous_flux_vector_lipschitz (weight point) (coefficient point)
      (hcoefSymmetric point) ellipticity hellipticity (hcoefCoercive point) viscosity first second
    apply h.trans
    dsimp only [vectorLip]
    gcongr
    · exact (hweightBounds point).2
    · exact hcoefNorm point
    · exact hcoefNorm point
    · exact hcoefNorm point
  · intro first second vector
    have h := Jang.weightedViscousCoefficientFlux_spatial_difference (weight first) (weight second)
      (coefficient first) (coefficient second) ellipticity hellipticity (hcoefCoercive first)
      (hcoefCoercive second) viscosity vector
    apply h.trans
    have hbound : |weight first| * (1 + ‖coefficient second‖ / ellipticity + |viscosity|) *
          ‖coefficient first - coefficient second‖ +
        |weight first - weight second| * (1 + |viscosity|) * ‖coefficient second‖ ≤
          spatialLip * ‖first - second‖ := by
      calc
        _ ≤ upper * (1 + coefficientBound / ellipticity + |viscosity|) * (coefficientLip * ‖first - second‖) +
            (densityLip * ‖first - second‖) * (1 + |viscosity|) * coefficientBound := by
          gcongr
          · exact (hweightBounds first).2
          · exact hcoefNorm second
          · exact hcoefDifference first second
          · exact hweightDifference first second
          · exact hcoefNorm second
        _ = _ := by dsimp only [spatialLip]; ring
    exact mul_le_mul_of_nonneg_right hbound (norm_nonneg vector)

end

end JSPPenrose.ViscousJangReflection
