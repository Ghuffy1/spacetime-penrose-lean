module

public import JSPPenrose.ZeroDirichletProfileStructure
public import JSPPenrose.UniformMetricProfileSpatial
public import JSPPenrose.ProfileUniformParameterEllipticity

/-! Common upper coefficient and slope bounds control every reflected profile extension. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Set Matrix NeumannReflection ViscousJangReflection
open scoped BigOperators ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise

theorem exists_uniform_dirichlet_profile_tail_bounds
    (normal : SpatialIndex) (scale : ℝ) (hscale : 0 < scale)
    (valueBound slopeBound ellipticity densityLower densityUpper matrixBound matrixLip densityLip prescribedLip : ℝ)
    (hvalueBound : 0 ≤ valueBound) (hslopeBound : 0 ≤ slopeBound)
    (hellipticity : 0 < ellipticity) (hdensityLower : 0 < densityLower)
    (hdensityUpper : 0 ≤ densityUpper) (hmatrixBound : 0 ≤ matrixBound)
    (hmatrixLip : 0 ≤ matrixLip) (hdensityLip : 0 ≤ densityLip) (hprescribedLip : 0 ≤ prescribedLip) :
    ∃ monotonicity > (0 : ℝ), ∃ vectorLip ≥ (0 : ℝ), ∃ spatialLip ≥ (0 : ℝ),
      ∀ (matrix : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ),
      (∀ point, 0 ≤ point normal → (matrix point).PosDef) →
      (∀ point, 0 ≤ point normal → ∀ vector : SpatialPoint,
        ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector)) →
      (∀ point, 0 ≤ point normal → ∀ row column, |matrix point row column| ≤ matrixBound) →
      (∀ row column, ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
        |matrix first row column - matrix second row column| ≤ matrixLip * ‖first - second‖) →
      (∀ row column, ¬(row = normal ↔ column = normal) →
        ∀ point, point normal = 0 → matrix point row column = 0) →
      (∀ point, 0 ≤ point normal → densityLower ≤ density point) →
      (∀ point, 0 ≤ point normal → |density point| ≤ densityUpper) →
      (∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
        |density first - density second| ≤ densityLip * ‖first - second‖) →
      (∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
        |prescribed first - prescribed second| ≤ prescribedLip * ‖first - second‖) →
      (∀ point, 0 ≤ point normal → |prescribed point| ≤ valueBound) →
      let flux := metricProfileEllipticExtension scale hscale
        (fun point => positiveMatrixFrame (reflectedMatrix normal matrix point))
        (evenExtension normal density) (evenExtension normal prescribed) slopeBound
      Continuous (Function.uncurry flux) ∧ (∀ point, flux point 0 = 0) ∧
      (∀ point first second, monotonicity * ‖first - second‖ ^ 2 ≤
        inner ℝ (flux point first - flux point second) (first - second)) ∧
      (∀ point first second, ‖flux point first - flux point second‖ ≤ vectorLip * ‖first - second‖) ∧
      (∀ first second vector, ‖flux first vector - flux second vector‖ ≤
        spatialLip * ‖first - second‖ * ‖vector‖) := by
  obtain ⟨monotonicity, hmonotonicity, hmonotone⟩ := exists_uniform_metric_profile_tail_ellipticity
    scale hscale valueBound (Real.sqrt (3 * matrixBound)) slopeBound densityLower ellipticity
    hvalueBound (Real.sqrt_nonneg _) hslopeBound hdensityLower hellipticity
  obtain ⟨tailLip, htailPositive, htail⟩ := exists_radialSlopeTail_lipschitz slopeBound
  obtain ⟨spatialLip, hspatialLip, hspatial⟩ := exists_uniform_metric_profile_spatial_bound
    scale hscale ellipticity matrixBound densityUpper matrixLip densityLip prescribedLip
    hellipticity hmatrixBound hdensityUpper hmatrixLip hdensityLip hprescribedLip
  let vectorLip := densityUpper * Real.exp 1 * (3 * matrixBound) + tailLip
  refine ⟨monotonicity, hmonotonicity, vectorLip, by dsimp only [vectorLip]; positivity,
    spatialLip, hspatialLip, ?_⟩
  intro matrix density prescribed hpositive hcoercive hentries hmatrix hmixed
    hdensityLowerAt hdensityUpperAt hdensity hprescribed hprescribedBound
  let reflected : SpatialPoint → CovariantTensor := reflectedMatrix normal matrix
  let weight := evenExtension normal density
  let value := evenExtension normal prescribed
  let frame := fun point => positiveMatrixFrame (reflected point)
  have hpositiveAt : ∀ point, (reflected point).PosDef := reflectedMatrix_posDef normal matrix hpositive
  have hmatrixNorm (point : SpatialPoint) : ‖reflected point‖ ≤ matrixBound := by
    apply (Matrix.norm_le_iff hmatrixBound).mpr
    intro row column
    simpa only [Real.norm_eq_abs] using reflectedMatrix_abs_le normal matrix matrixBound hentries point row column
  have hmatrixDistance (first second : SpatialPoint) :
      ‖reflected first - reflected second‖ ≤ matrixLip * ‖first - second‖ := by
    apply (Matrix.norm_le_iff (mul_nonneg hmatrixLip (norm_nonneg _))).mpr
    intro row column
    simpa only [Matrix.sub_apply, Real.norm_eq_abs] using
      reflectedMatrix_entry_lipschitz normal matrix matrixLip hmatrixLip hmatrix hmixed row column first second
  have hmatrixContinuous : Continuous reflected := by
    have h : LipschitzWith (NNReal.mk matrixLip hmatrixLip) reflected := by
      apply LipschitzWith.of_dist_le_mul
      intro first second
      simpa only [dist_eq_norm, NNReal.coe_mk] using hmatrixDistance first second
    exact h.continuous
  have hweightBounds := reflectedDensity_bounds normal density densityLower densityUpper
    hdensityLowerAt hdensityUpperAt
  have hweightDistance := evenExtension_lipschitz normal density densityLip hdensityLip hdensity
  have hvalueDistance := evenExtension_lipschitz normal prescribed prescribedLip hprescribedLip hprescribed
  have hweightContinuous : Continuous weight := by
    have h : LipschitzWith (NNReal.mk densityLip hdensityLip) weight := by
      apply LipschitzWith.of_dist_le_mul
      intro first second
      simpa only [dist_eq_norm, Real.norm_eq_abs, weight, NNReal.coe_mk] using hweightDistance first second
    exact h.continuous
  have hvalueContinuous : Continuous value := by
    have h : LipschitzWith (NNReal.mk prescribedLip hprescribedLip) value := by
      apply LipschitzWith.of_dist_le_mul
      intro first second
      simpa only [dist_eq_norm, Real.norm_eq_abs, value, NNReal.coe_mk] using hvalueDistance first second
    exact h.continuous
  have hframeContinuous : Continuous frame :=
    positiveMatrixFrame_continuous reflected hmatrixContinuous (fun point => (hpositiveAt point).posSemidef)
  have hcoerciveAt (point vector : SpatialPoint) :
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (reflected point) vector) := by
    have h := reflectedCoefficient_coercive normal (fun point => Elliptic.matrixCLM (matrix point))
      ellipticity (fun point hp vector => by simpa only [real_inner_comm] using hcoercive point hp vector)
      point vector
    simpa only [reflectedCoefficient_eq_matrix, real_inner_comm] using h
  have hframeBound (point : SpatialPoint) : ‖frame point‖ ≤ Real.sqrt (3 * matrixBound) := by
    have hnorm : ‖frame point‖ ^ 2 ≤ 3 * matrixBound := by
      rw [pow_two, ← ContinuousLinearMap.norm_adjoint_comp_self,
        positiveMatrixFrame_gram _ (hpositiveAt point).posSemidef]
      have h := reflectedCoefficient_norm_bound normal matrix matrixBound hmatrixBound hentries point
      simpa only [reflectedCoefficient_eq_matrix] using h
    have hsqrt := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hmatrixBound)
    nlinarith only [hnorm, hsqrt, norm_nonneg (frame point), Real.sqrt_nonneg (3 * matrixBound)]
  have hframeLower (point vector : SpatialPoint) : ellipticity * ‖vector‖ ^ 2 ≤ ‖frame point vector‖ ^ 2 := by
    rw [positiveMatrixFrame_norm_sq _ (hpositiveAt point).posSemidef]
    exact hcoerciveAt point vector
  have hvalueBoundAt (point : SpatialPoint) : |value point| ≤ valueBound :=
    (reflectedDensity_bounds normal prescribed (-valueBound) valueBound
      (fun other hp => (abs_le.mp (hprescribedBound other hp)).1) hprescribedBound point).2
  let flux := metricProfileEllipticExtension scale hscale frame weight value slopeBound
  refine ⟨metricProfileEllipticExtension_continuous scale hscale frame hframeContinuous
    weight value hweightContinuous hvalueContinuous slopeBound,
    metricProfileEllipticExtension_zero scale hscale frame weight value slopeBound, ?_, ?_, ?_⟩
  · intro point first second
    exact hmonotone frame weight value point (hframeBound point) (hframeLower point)
      (hweightBounds point).1 (hvalueBoundAt point) first second
  · intro point first second
    have h := metricProfileEllipticExtension_lipschitz_bound scale hscale frame weight value
      slopeBound tailLip htail (Real.sqrt (3 * matrixBound)) densityUpper (Real.sqrt_nonneg _)
      hdensityUpper point (hframeBound point) (hweightBounds point).2 first second
    simpa only [abs_zero, add_zero, Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hmatrixBound),
      vectorLip] using h
  · intro first second vector
    change ‖metricProfileEllipticExtension scale hscale frame weight value slopeBound first vector -
      metricProfileEllipticExtension scale hscale frame weight value slopeBound second vector‖ ≤ _
    rw [metricProfileEllipticExtension_spatial_difference]
    exact hspatial reflected weight value hpositiveAt hmatrixNorm hcoerciveAt
      (fun point => (hweightBounds point).2) hmatrixDistance hweightDistance hvalueDistance first second vector

end

end JSPPenrose.CoupledWarp
