module

public import JSPPenrose.CoupledSpatialCoefficient
public import Mathlib.Analysis.Matrix.Normed

/-! Shared coefficient bounds give a shared spatial modulus for the actual profile flux. -/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

theorem exists_uniform_metric_profile_spatial_bound
    (scale : ℝ) (hscale : 0 < scale)
    (matrixLower matrixBound densityBound matrixLip densityLip prescribedLip : ℝ)
    (hmatrixLower : 0 < matrixLower) (hmatrixBound : 0 ≤ matrixBound)
    (hdensityBound : 0 ≤ densityBound) (hmatrixLip : 0 ≤ matrixLip)
    (hdensityLip : 0 ≤ densityLip) (hprescribedLip : 0 ≤ prescribedLip) :
    ∃ constant ≥ (0 : ℝ),
      ∀ (matrix : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ),
        (∀ point, (matrix point).PosDef) → (∀ point, ‖matrix point‖ ≤ matrixBound) →
        (∀ point vector, matrixLower * ‖vector‖ ^ 2 ≤
          inner ℝ vector (Elliptic.matrixCLM (matrix point) vector)) →
        (∀ point, |density point| ≤ densityBound) →
        (∀ first second, ‖matrix first - matrix second‖ ≤ matrixLip * ‖first - second‖) →
        (∀ first second, |density first - density second| ≤ densityLip * ‖first - second‖) →
        (∀ first second, |prescribed first - prescribed second| ≤ prescribedLip * ‖first - second‖) →
        ∀ first second covector,
          ‖metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrix other))
              density prescribed 0 first covector -
            metricViscousProfileFlux scale hscale (fun other => positiveMatrixFrame (matrix other))
              density prescribed 0 second covector‖ ≤ constant * ‖first - second‖ * ‖covector‖ := by
  obtain ⟨rawConstant, hrawConstant, hraw⟩ := exists_rawCoordinateFlux_spatial_bound
    scale matrixLower matrixBound 0 hscale hmatrixLower hmatrixBound le_rfl
  obtain ⟨matrixConstant, hmatrixConstant, hmatrixAction⟩ := exists_matrix_action_bound
  let constant := densityBound * rawConstant * (matrixLip + prescribedLip) +
    densityLip * Real.exp 1 * matrixConstant * matrixBound
  refine ⟨constant, by dsimp only [constant]; positivity, ?_⟩
  intro matrix density prescribed hpositive hnorm hcoercive hdensity hmatrixDistance
    hdensityDistance hprescribedDistance first second covector
  let firstFlux := rawCoordinateFluxWeight scale hscale (matrix first) (prescribed first) covector •
    Elliptic.matrixCLM (matrix first) covector
  let secondFlux := rawCoordinateFluxWeight scale hscale (matrix second) (prescribed second) covector •
    Elliptic.matrixCLM (matrix second) covector
  have hrawDistance : ‖firstFlux - secondFlux‖ ≤
      rawConstant * (matrixLip + prescribedLip) * ‖first - second‖ * ‖covector‖ := by
    have h := hraw (matrix second) (matrix first) (hnorm second) (hnorm first)
      (hcoercive second) (hcoercive first) (prescribed second) (prescribed first) 0 le_rfl le_rfl covector
    simp only [add_zero] at h
    apply h.trans
    calc
      _ ≤ rawConstant * ((matrixLip + prescribedLip) * ‖first - second‖) * ‖covector‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_left _ hrawConstant.le
        simpa only [add_mul] using add_le_add (hmatrixDistance first second) (hprescribedDistance first second)
      _ = _ := by ring
  have hweight : 0 < rawCoordinateFluxWeight scale hscale (matrix second) (prescribed second) covector ∧
      rawCoordinateFluxWeight scale hscale (matrix second) (prescribed second) covector ≤ Real.exp 1 := by
    unfold rawCoordinateFluxWeight
    rw [← frame_raw_height (matrix second) (hpositive second) scale hscale (prescribed second) covector]
    have hnormSquare := positiveMatrixFrame_norm_sq (matrix second) (hpositive second).posSemidef covector
    have hequal : normSquareFluxWeight (profileLapse scale)
        (profileHeight scale hscale (prescribed second, positiveMatrixFrame (matrix second) covector))
        (inner ℝ covector (Elliptic.matrixCLM (matrix second) covector)) =
        fluxWeight (profileLapse scale)
          (profileHeight scale hscale (prescribed second, positiveMatrixFrame (matrix second) covector))
          (positiveMatrixFrame (matrix second) covector) := by
      simp only [fluxWeight, heightDenominator, normSquareFluxWeight, hnormSquare]
    rw [hequal]
    exact ⟨fluxWeight_pos _ (profileLapse_pos scale) _ _,
      (fluxWeight_le_lapse _ (profileLapse_pos scale) _ _).trans (profileLapse_le_exp_one hscale _)⟩
  have hrawNorm : ‖secondFlux‖ ≤ Real.exp 1 * matrixConstant * matrixBound * ‖covector‖ := by
    dsimp only [secondFlux]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hweight.1]
    have hmatrixNorm := (hmatrixAction (matrix second) covector).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hnorm second) hmatrixConstant.le) (norm_nonneg _))
    calc
      _ ≤ Real.exp 1 * (matrixConstant * matrixBound * ‖covector‖) :=
        mul_le_mul hweight.2 hmatrixNorm (norm_nonneg _) (Real.exp_pos 1).le
      _ = _ := by ring
  rw [positiveMatrix_viscous_flux_eq scale hscale matrix density prescribed 0 first covector (hpositive first),
    positiveMatrix_viscous_flux_eq scale hscale matrix density prescribed 0 second covector (hpositive second)]
  simp only [add_zero]
  change ‖density first • firstFlux - density second • secondFlux‖ ≤ _
  have hsplit : density first • firstFlux - density second • secondFlux =
      density first • (firstFlux - secondFlux) + (density first - density second) • secondFlux := by module
  rw [hsplit]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ densityBound * (rawConstant * (matrixLip + prescribedLip) * ‖first - second‖ * ‖covector‖) +
        (densityLip * ‖first - second‖) *
          (Real.exp 1 * matrixConstant * matrixBound * ‖covector‖) :=
      add_le_add (mul_le_mul (hdensity first) hrawDistance (norm_nonneg _) hdensityBound)
        (mul_le_mul (hdensityDistance first second) hrawNorm (norm_nonneg _) (by positivity))
    _ = _ := by dsimp only [constant]; ring

end

end JSPPenrose.CoupledWarp
