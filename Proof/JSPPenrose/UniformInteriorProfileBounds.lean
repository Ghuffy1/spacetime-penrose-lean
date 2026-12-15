module

public import JSPPenrose.ProfileUniformParameterEllipticity
public import JSPPenrose.UniformMetricProfileSpatial

/-! Common local coefficient bounds control the original zero-viscosity profile flux. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.CoupledWarp

open Matrix Metric Set
open scoped Topology RealInnerProductSpace Matrix.Norms.Elementwise

theorem exists_uniform_interior_profile_bounds
    (scale : ℝ) (hscale : 0 < scale)
    (valueBound slopeBound matrixLower matrixBound densityLower densityBound matrixLip densityLip prescribedLip : ℝ)
    (hvalueBound : 0 ≤ valueBound) (hslopeBound : 0 ≤ slopeBound)
    (hmatrixLower : 0 < matrixLower) (hmatrixBound : 0 ≤ matrixBound)
    (hdensityLower : 0 < densityLower) (hdensityBound : 0 ≤ densityBound)
    (hmatrixLip : 0 ≤ matrixLip) (hdensityLip : 0 ≤ densityLip) (hprescribedLip : 0 ≤ prescribedLip) :
    ∃ ellipticity > (0 : ℝ), ∃ vectorLip ≥ (0 : ℝ), ∃ spatialLip ≥ (0 : ℝ),
      ∀ (region : Set SpatialPoint) (matrix : TensorField) (density prescribed : SpatialPoint → ℝ),
        (∀ point, (matrix point).PosSemidef) →
        (∀ point ∈ region, (matrix point).PosDef) →
        (∀ point ∈ region, ‖matrix point‖ ≤ matrixBound) →
        (∀ point ∈ region, ∀ vector : SpatialPoint,
          matrixLower * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector)) →
        (∀ point ∈ region, densityLower ≤ density point) →
        (∀ point ∈ region, |density point| ≤ densityBound) →
        (∀ first ∈ region, ∀ second ∈ region, ‖matrix first - matrix second‖ ≤ matrixLip * ‖first - second‖) →
        (∀ first ∈ region, ∀ second ∈ region, |density first - density second| ≤ densityLip * ‖first - second‖) →
        (∀ first ∈ region, ∀ second ∈ region, |prescribed first - prescribed second| ≤ prescribedLip * ‖first - second‖) →
        (∀ point ∈ region, |prescribed point| ≤ valueBound) →
        let flux := metricProfileEllipticExtension scale hscale
          (fun point => positiveMatrixFrame (matrix point)) density prescribed slopeBound
        (∀ point ∈ region, ∀ first second,
          ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ (flux point first - flux point second) (first - second)) ∧
        (∀ point ∈ region, ∀ first second,
          ‖flux point first - flux point second‖ ≤ vectorLip * ‖first - second‖) ∧
        ∀ first ∈ region, ∀ second ∈ region, ∀ vector,
          ‖flux first vector - flux second vector‖ ≤ spatialLip * ‖first - second‖ * ‖vector‖ := by
  obtain ⟨matrixConstant, hmatrixConstant, hmatrixAction⟩ := exists_matrix_action_bound
  let frameBound := Real.sqrt (matrixConstant * matrixBound)
  have hframeBound : 0 ≤ frameBound := Real.sqrt_nonneg _
  obtain ⟨ellipticity, hellipticity, hmonotone⟩ := exists_uniform_metric_profile_tail_ellipticity
    scale hscale valueBound frameBound slopeBound densityLower matrixLower
    hvalueBound hframeBound hslopeBound hdensityLower hmatrixLower
  obtain ⟨tailLip, _, htail⟩ := exists_radialSlopeTail_lipschitz slopeBound
  obtain ⟨rawConstant, hrawConstant, hraw⟩ := exists_rawCoordinateFlux_spatial_bound
    scale matrixLower matrixBound 0 hscale hmatrixLower hmatrixBound le_rfl
  let vectorLip := densityBound * Real.exp 1 * frameBound ^ 2 + tailLip
  let spatialLip := densityBound * rawConstant * (matrixLip + prescribedLip) +
    densityLip * Real.exp 1 * matrixConstant * matrixBound
  have hvectorLip : 0 ≤ vectorLip := by dsimp only [vectorLip]; positivity
  have hspatialLip : 0 ≤ spatialLip := by dsimp only [spatialLip]; positivity
  refine ⟨ellipticity, hellipticity, vectorLip, hvectorLip, spatialLip, hspatialLip, ?_⟩
  intro region matrix density prescribed hsemidefinite hpositive hmatrix hcoercive hdensityLowerAt
    hdensity hmatrixDistance hdensityDistance hprescribedDistance hprescribed
  let frame := fun point => positiveMatrixFrame (matrix point)
  let flux := metricProfileEllipticExtension scale hscale frame density prescribed slopeBound
  have hframeNorm (point : SpatialPoint) (hpoint : point ∈ region) : ‖frame point‖ ≤ frameBound := by
    have hoperator : ‖Elliptic.matrixCLM (matrix point)‖ ≤ matrixConstant * matrixBound := by
      apply (Elliptic.matrixCLM (matrix point)).opNorm_le_bound (mul_nonneg hmatrixConstant.le hmatrixBound)
      intro vector
      exact (hmatrixAction (matrix point) vector).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hmatrix point hpoint) hmatrixConstant.le) (norm_nonneg vector))
    have hsquare : ‖frame point‖ ^ 2 ≤ matrixConstant * matrixBound := by
      rw [pow_two, ← ContinuousLinearMap.norm_adjoint_comp_self,
        positiveMatrixFrame_gram (matrix point) (hsemidefinite point)]
      exact hoperator
    exact Real.le_sqrt_of_sq_le hsquare
  have hframeCoercive (point : SpatialPoint) (hpoint : point ∈ region) (vector : SpatialPoint) :
      matrixLower * ‖vector‖ ^ 2 ≤ ‖frame point vector‖ ^ 2 := by
    rw [positiveMatrixFrame_norm_sq (matrix point) (hsemidefinite point)]
    exact hcoercive point hpoint vector
  refine ⟨?_, ?_, ?_⟩
  · intro point hpoint first second
    exact hmonotone frame density prescribed point (hframeNorm point hpoint) (hframeCoercive point hpoint)
      (hdensityLowerAt point hpoint) (hprescribed point hpoint) first second
  · intro point hpoint first second
    have h := metricProfileEllipticExtension_lipschitz_bound scale hscale frame density prescribed slopeBound
      tailLip htail frameBound densityBound hframeBound hdensityBound point
      (hframeNorm point hpoint) (hdensity point hpoint) first second
    simpa only [abs_zero, add_zero, vectorLip] using h
  · intro first hfirst second hsecond vector
    let firstFlux := rawCoordinateFluxWeight scale hscale (matrix first) (prescribed first) vector •
      Elliptic.matrixCLM (matrix first) vector
    let secondFlux := rawCoordinateFluxWeight scale hscale (matrix second) (prescribed second) vector •
      Elliptic.matrixCLM (matrix second) vector
    have hrawDistance : ‖firstFlux - secondFlux‖ ≤
        rawConstant * (matrixLip + prescribedLip) * ‖first - second‖ * ‖vector‖ := by
      have h := hraw (matrix second) (matrix first) (hmatrix second hsecond) (hmatrix first hfirst)
        (hcoercive second hsecond) (hcoercive first hfirst) (prescribed second) (prescribed first) 0 le_rfl le_rfl vector
      simp only [add_zero] at h
      apply h.trans
      have hvariation := add_le_add (hmatrixDistance first hfirst second hsecond)
        (hprescribedDistance first hfirst second hsecond)
      calc
        _ ≤ rawConstant * ((matrixLip + prescribedLip) * ‖first - second‖) * ‖vector‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg vector)
          apply mul_le_mul_of_nonneg_left _ hrawConstant.le
          simpa only [add_mul] using hvariation
        _ = _ := by ring
    have hweight : 0 < rawCoordinateFluxWeight scale hscale (matrix second) (prescribed second) vector ∧
        rawCoordinateFluxWeight scale hscale (matrix second) (prescribed second) vector ≤ Real.exp 1 := by
      unfold rawCoordinateFluxWeight
      rw [← frame_raw_height (matrix second) (hpositive second hsecond) scale hscale (prescribed second) vector]
      have hnormSquare := positiveMatrixFrame_norm_sq (matrix second) (hsemidefinite second) vector
      have hequal : normSquareFluxWeight (profileLapse scale)
          (profileHeight scale hscale (prescribed second, frame second vector))
          (inner ℝ vector (Elliptic.matrixCLM (matrix second) vector)) =
          fluxWeight (profileLapse scale)
            (profileHeight scale hscale (prescribed second, frame second vector)) (frame second vector) := by
        simp only [frame, fluxWeight, heightDenominator, normSquareFluxWeight, hnormSquare]
      rw [hequal]
      exact ⟨fluxWeight_pos _ (profileLapse_pos scale) _ _,
        (fluxWeight_le_lapse _ (profileLapse_pos scale) _ _).trans (profileLapse_le_exp_one hscale _)⟩
    have hrawNorm : ‖secondFlux‖ ≤ Real.exp 1 * matrixConstant * matrixBound * ‖vector‖ := by
      dsimp only [secondFlux]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hweight.1]
      have hmatrixNorm := (hmatrixAction (matrix second) vector).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hmatrix second hsecond) hmatrixConstant.le) (norm_nonneg vector))
      exact (mul_le_mul hweight.2 hmatrixNorm (norm_nonneg _) (Real.exp_pos 1).le).trans_eq (by ring)
    change ‖flux first vector - flux second vector‖ ≤ _
    rw [metricProfileEllipticExtension_spatial_difference,
      positiveMatrix_viscous_flux_eq scale hscale matrix density prescribed 0 first vector (hpositive first hfirst),
      positiveMatrix_viscous_flux_eq scale hscale matrix density prescribed 0 second vector (hpositive second hsecond)]
    simp only [add_zero]
    change ‖density first • firstFlux - density second • secondFlux‖ ≤ _
    have hsplit : density first • firstFlux - density second • secondFlux =
        density first • (firstFlux - secondFlux) + (density first - density second) • secondFlux := by module
    rw [hsplit]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      _ ≤ densityBound * (rawConstant * (matrixLip + prescribedLip) * ‖first - second‖ * ‖vector‖) +
          (densityLip * ‖first - second‖) * (Real.exp 1 * matrixConstant * matrixBound * ‖vector‖) :=
        add_le_add (mul_le_mul (hdensity first hfirst) hrawDistance (norm_nonneg _) hdensityBound)
          (mul_le_mul (hdensityDistance first hfirst second hsecond) hrawNorm (norm_nonneg _) (by positivity))
      _ = _ := by dsimp only [spatialLip]; ring

end JSPPenrose.CoupledWarp
