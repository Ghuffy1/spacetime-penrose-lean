module

public import JSPPenrose.ProfileDirichletReflection
public import JSPPenrose.ReflectedViscousCoefficients
public import Mathlib.Analysis.Matrix.Normed

/-! Structural estimates for the actual odd-reflected profile equation. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Set Matrix NeumannReflection ViscousJangReflection
open scoped BigOperators ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise

theorem exists_dirichlet_reflected_profile_bounds
    (normal : SpatialIndex) (scale : ℝ) (hscale : 0 < scale)
    (matrix : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ)
    (ellipticity densityLower densityUpper matrixBound matrixLip densityLip prescribedLip viscosity : ℝ)
    (hellipticity : 0 < ellipticity) (hdensityLower : 0 < densityLower)
    (hdensityUpper : 0 ≤ densityUpper) (hmatrixBound : 0 ≤ matrixBound)
    (hmatrixLip : 0 ≤ matrixLip) (hdensityLip : 0 ≤ densityLip)
    (hprescribedLip : 0 ≤ prescribedLip) (hviscosity : 0 < viscosity)
    (hpositive : ∀ point, 0 ≤ point normal → (matrix point).PosDef)
    (hcoercive : ∀ point, 0 ≤ point normal → ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector))
    (hentries : ∀ point, 0 ≤ point normal → ∀ row column,
      |matrix point row column| ≤ matrixBound)
    (hmatrix : ∀ row column, ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |matrix first row column - matrix second row column| ≤ matrixLip * ‖first - second‖)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point, point normal = 0 → matrix point row column = 0)
    (hdensityLowerAt : ∀ point, 0 ≤ point normal → densityLower ≤ density point)
    (hdensityUpperAt : ∀ point, 0 ≤ point normal → |density point| ≤ densityUpper)
    (hdensity : ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |density first - density second| ≤ densityLip * ‖first - second‖)
    (hprescribed : ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |prescribed first - prescribed second| ≤ prescribedLip * ‖first - second‖) :
    let flux := dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity
    ∃ monotonicity > (0 : ℝ), ∃ vectorLip ≥ (0 : ℝ), ∃ spatialLip ≥ (0 : ℝ),
      Continuous (Function.uncurry flux) ∧ (∀ point, flux point 0 = 0) ∧
      (∀ point first second, monotonicity * ‖first - second‖ ^ 2 ≤
        inner ℝ (flux point first - flux point second) (first - second)) ∧
      (∀ point first second, ‖flux point first - flux point second‖ ≤ vectorLip * ‖first - second‖) ∧
      (∀ first second vector, ‖flux first vector - flux second vector‖ ≤
        spatialLip * ‖first - second‖ * ‖vector‖) := by
  let reflected : SpatialPoint → CovariantTensor := reflectedMatrix normal matrix
  let weight := evenExtension normal density
  let value := evenExtension normal prescribed
  let frame := fun point => positiveMatrixFrame (reflected point)
  let flux := dirichletReflectedProfileFlux normal scale hscale matrix density prescribed viscosity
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
  have hframeLower (point vector : SpatialPoint) : ellipticity * ‖vector‖ ^ 2 ≤ ‖frame point vector‖ ^ 2 := by
    rw [positiveMatrixFrame_norm_sq _ (hpositiveAt point).posSemidef]
    exact hcoerciveAt point vector
  have hframeBound (point : SpatialPoint) : ‖frame point‖ ≤ Real.sqrt (3 * matrixBound) := by
    have hnorm : ‖frame point‖ ^ 2 ≤ 3 * matrixBound := by
      rw [pow_two, ← ContinuousLinearMap.norm_adjoint_comp_self,
        positiveMatrixFrame_gram _ (hpositiveAt point).posSemidef]
      have h := reflectedCoefficient_norm_bound normal matrix matrixBound hmatrixBound hentries point
      simpa only [reflectedCoefficient_eq_matrix] using h
    have hsqrt := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hmatrixBound)
    nlinarith only [hnorm, hsqrt, norm_nonneg (frame point), Real.sqrt_nonneg (3 * matrixBound)]
  obtain ⟨rawConstant, hrawConstant, hraw⟩ := exists_rawCoordinateFlux_spatial_bound
    scale ellipticity matrixBound viscosity hscale hellipticity hmatrixBound hviscosity.le
  obtain ⟨matrixConstant, hmatrixConstant, hmatrixAction⟩ := exists_matrix_action_bound
  let vectorLip := densityUpper * (Real.exp 1 + viscosity) * (3 * matrixBound)
  let spatialLip := densityUpper * rawConstant * (matrixLip + prescribedLip) +
    densityLip * (Real.exp 1 + viscosity) * matrixConstant * matrixBound
  refine ⟨densityLower * viscosity * ellipticity, by positivity,
    vectorLip, by dsimp [vectorLip]; positivity,
    spatialLip, by dsimp [spatialLip]; positivity, ?_, ?_, ?_, ?_, ?_⟩
  · exact metricViscousProfileFlux_continuous scale hscale frame hframeContinuous weight value
      hweightContinuous hvalueContinuous viscosity
  · intro point
    exact metricViscousProfileFlux_zero scale hscale frame weight value viscosity point
  · intro point first second
    exact metricViscousProfileFlux_strongly_monotone scale hscale frame weight value viscosity
      densityLower ellipticity hviscosity.le hdensityLower.le point (hweightBounds point).1
      (hframeLower point) first second
  · intro point first second
    have h := metricViscousProfileFlux_lipschitz_bound scale hscale frame weight value viscosity
      (Real.sqrt (3 * matrixBound)) densityUpper (Real.sqrt_nonneg _) hdensityUpper point
      (hframeBound point) (hweightBounds point).2 first second
    simpa only [abs_of_pos hviscosity, Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hmatrixBound),
      vectorLip, dirichletReflectedProfileFlux, frame, weight, value, reflected] using h
  · intro first second covector
    let firstFlux := (rawCoordinateFluxWeight scale hscale (reflected first) (value first) covector + viscosity) •
      Elliptic.matrixCLM (reflected first) covector
    let secondFlux := (rawCoordinateFluxWeight scale hscale (reflected second) (value second) covector + viscosity) •
      Elliptic.matrixCLM (reflected second) covector
    have hrawDistance : ‖firstFlux - secondFlux‖ ≤
        rawConstant * (matrixLip + prescribedLip) * ‖first - second‖ * ‖covector‖ := by
      have h := hraw (reflected second) (reflected first) (hmatrixNorm second) (hmatrixNorm first)
        (hcoerciveAt second) (hcoerciveAt first) (value second) (value first) viscosity hviscosity.le le_rfl covector
      apply h.trans
      calc
        _ ≤ rawConstant * ((matrixLip + prescribedLip) * ‖first - second‖) * ‖covector‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          apply mul_le_mul_of_nonneg_left _ hrawConstant.le
          simpa only [add_mul] using add_le_add (hmatrixDistance first second) (hvalueDistance first second)
        _ = _ := by ring
    have hweight : 0 < rawCoordinateFluxWeight scale hscale (reflected second) (value second) covector ∧
        rawCoordinateFluxWeight scale hscale (reflected second) (value second) covector ≤ Real.exp 1 := by
      unfold rawCoordinateFluxWeight
      rw [← frame_raw_height (reflected second) (hpositiveAt second) scale hscale (value second) covector]
      have hnorm := positiveMatrixFrame_norm_sq (reflected second) (hpositiveAt second).posSemidef covector
      have hid : normSquareFluxWeight (profileLapse scale)
          (profileHeight scale hscale (value second, frame second covector))
          (inner ℝ covector (Elliptic.matrixCLM (reflected second) covector)) =
          fluxWeight (profileLapse scale) (profileHeight scale hscale (value second, frame second covector))
            (frame second covector) := by
        change ‖frame second covector‖ ^ 2 = _ at hnorm
        simp only [fluxWeight, heightDenominator, normSquareFluxWeight, hnorm]
      rw [hid]
      exact ⟨fluxWeight_pos (profileLapse scale) (profileLapse_pos scale) _ _,
        (fluxWeight_le_lapse (profileLapse scale) (profileLapse_pos scale) _ _).trans
          (profileLapse_le_exp_one hscale _)⟩
    have hrawNorm : ‖secondFlux‖ ≤
        (Real.exp 1 + viscosity) * matrixConstant * matrixBound * ‖covector‖ := by
      dsimp only [secondFlux]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hweight.1.le hviscosity.le)]
      have hmatrixNormAt := (hmatrixAction (reflected second) covector).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hmatrixNorm second) hmatrixConstant.le) (norm_nonneg _))
      calc
        _ ≤ (Real.exp 1 + viscosity) * (matrixConstant * matrixBound * ‖covector‖) :=
          mul_le_mul ((show _ + viscosity ≤ Real.exp 1 + viscosity from add_le_add hweight.2 le_rfl)) hmatrixNormAt (norm_nonneg _) (by positivity)
        _ = _ := by ring
    change ‖metricViscousProfileFlux scale hscale frame weight value viscosity first covector -
      metricViscousProfileFlux scale hscale frame weight value viscosity second covector‖ ≤ _
    rw [positiveMatrix_viscous_flux_eq scale hscale reflected weight value viscosity first covector (hpositiveAt first),
      positiveMatrix_viscous_flux_eq scale hscale reflected weight value viscosity second covector (hpositiveAt second)]
    change ‖weight first • firstFlux - weight second • secondFlux‖ ≤ _
    have hsplit : weight first • firstFlux - weight second • secondFlux =
        weight first • (firstFlux - secondFlux) + (weight first - weight second) • secondFlux := by module
    rw [hsplit]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      _ ≤ densityUpper * (rawConstant * (matrixLip + prescribedLip) * ‖first - second‖ * ‖covector‖) +
          (densityLip * ‖first - second‖) *
            ((Real.exp 1 + viscosity) * matrixConstant * matrixBound * ‖covector‖) :=
        add_le_add (mul_le_mul (hweightBounds first).2 hrawDistance (norm_nonneg _) hdensityUpper)
          (mul_le_mul (hweightDistance first second) hrawNorm (norm_nonneg _) (by positivity))
      _ = _ := by dsimp only [spatialLip]; ring

end

end JSPPenrose.CoupledWarp
