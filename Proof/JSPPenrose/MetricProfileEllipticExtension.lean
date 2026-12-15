module

public import JSPPenrose.RadialSlopeTail
public import JSPPenrose.MetricProfileBoundedSlopeEllipticity

/-! A uniformly elliptic slope extension agrees with the actual flux on bounded gradients. -/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology NNReal RealInnerProductSpace Matrix.Norms.Elementwise

def metricProfileEllipticExtension
    (scale : ℝ) (hscale : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (density prescribed : SpatialPoint → ℝ) (threshold : ℝ)
    (point slope : SpatialPoint) : SpatialPoint :=
  metricViscousProfileFlux scale hscale frame density prescribed 0 point slope +
    radialSlopeTail threshold slope

theorem metricProfileEllipticExtension_eq
    (scale : ℝ) (hscale : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (density prescribed : SpatialPoint → ℝ) (threshold : ℝ) (hthreshold : 0 ≤ threshold)
    (point slope : SpatialPoint) (hslope : ‖slope‖ ≤ threshold) :
    metricProfileEllipticExtension scale hscale frame density prescribed threshold point slope =
      metricViscousProfileFlux scale hscale frame density prescribed 0 point slope := by
  rw [metricProfileEllipticExtension, radialSlopeTail_eq_zero threshold hthreshold slope hslope, add_zero]

theorem metricProfileEllipticExtension_zero
    (scale : ℝ) (hscale : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (density prescribed : SpatialPoint → ℝ) (threshold : ℝ) (point : SpatialPoint) :
    metricProfileEllipticExtension scale hscale frame density prescribed threshold point 0 = 0 := by
  simp only [metricProfileEllipticExtension, radialSlopeTail, smul_zero,
    metricViscousProfileFlux_zero, add_zero]

theorem metricProfileEllipticExtension_continuous
    (scale : ℝ) (hscale : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (hframe : Continuous frame)
    (density prescribed : SpatialPoint → ℝ) (hdensity : Continuous density)
    (hprescribed : Continuous prescribed) (threshold : ℝ) :
    Continuous (Function.uncurry
      (metricProfileEllipticExtension scale hscale frame density prescribed threshold)) := by
  exact (metricViscousProfileFlux_continuous scale hscale frame hframe density prescribed
    hdensity hprescribed 0).add ((radialSlopeTail_contDiff threshold).continuous.comp continuous_snd)

theorem metricProfileEllipticExtension_contDiffOn
    (scale : ℝ) (hscale : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (density prescribed : SpatialPoint → ℝ) (threshold : ℝ) (region : Set SpatialPoint)
    (hflux : ContDiffOn ℝ ∞ (fun pair : SpatialPoint × SpatialPoint =>
      metricViscousProfileFlux scale hscale frame density prescribed 0 pair.1 pair.2) (region ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry
      (metricProfileEllipticExtension scale hscale frame density prescribed threshold)) (region ×ˢ univ) := by
  exact hflux.add (((radialSlopeTail_contDiff threshold).comp contDiff_snd).contDiffOn)

theorem hasFDerivAt_metricProfileEllipticExtension
    (scale : ℝ) (hscale : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (density prescribed : SpatialPoint → ℝ) (threshold : ℝ) (point slope : SpatialPoint) :
    HasFDerivAt (metricProfileEllipticExtension scale hscale frame density prescribed threshold point)
      (metricProfileSlopeDerivative scale hscale frame density prescribed 0 point slope +
        radialSlopeTailDerivative threshold slope) slope :=
  (hasFDerivAt_metricViscousProfileFlux scale hscale frame density prescribed 0 point slope).add
    (hasFDerivAt_radialSlopeTail threshold slope)

theorem metricProfileEllipticExtension_slope_lower
    (scale : ℝ) (hscale : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (density prescribed : SpatialPoint → ℝ) (threshold : ℝ) (hthreshold : 0 ≤ threshold)
    (point : SpatialPoint) (hdensity : 0 ≤ density point) (ellipticity : ℝ)
    (hbounded : ∀ slope : SpatialPoint, ‖slope‖ ≤ threshold + 1 → ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector
        (fderiv ℝ (metricViscousProfileFlux scale hscale frame density prescribed 0 point) slope vector))
    (slope vector : SpatialPoint) :
    min ellipticity 1 * ‖vector‖ ^ 2 ≤ inner ℝ vector
      (fderiv ℝ (metricProfileEllipticExtension scale hscale frame density prescribed threshold point)
        slope vector) := by
  have hactual := hasFDerivAt_metricViscousProfileFlux scale hscale frame density prescribed 0 point slope
  rw [(hasFDerivAt_metricProfileEllipticExtension scale hscale frame density prescribed
    threshold point slope).fderiv, ContinuousLinearMap.add_apply, inner_add_right]
  by_cases hsmall : ‖slope‖ ≤ threshold + 1
  · have hlocal := hbounded slope hsmall vector
    rw [hactual.fderiv] at hlocal
    have htail := radialSlopeTailDerivative_nonnegative threshold slope vector
    have hmin := mul_le_mul_of_nonneg_right (min_le_left ellipticity (1 : ℝ)) (sq_nonneg ‖vector‖)
    linarith
  · have htail := radialSlopeTailDerivative_lower_outside threshold hthreshold slope (le_of_not_ge hsmall) vector
    have hpositive := metricProfileSlopeDerivative_coercive scale hscale frame density prescribed
      0 0 0 (by norm_num) (by norm_num) point slope hdensity
      (fun current => by simpa only [zero_mul] using sq_nonneg ‖frame point current‖) vector
    have hnonnegative : 0 ≤ inner ℝ vector
        (metricProfileSlopeDerivative scale hscale frame density prescribed 0 point slope vector) := by
      simpa only [mul_zero, zero_mul] using hpositive
    have hmin := mul_le_mul_of_nonneg_right (min_le_right ellipticity (1 : ℝ)) (sq_nonneg ‖vector‖)
    linarith

private theorem strongly_monotone_of_slope_derivative
    (flux : SpatialPoint → SpatialPoint) (derivative : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (hderivative : ∀ slope, HasFDerivAt flux (derivative slope) slope) (ellipticity : ℝ)
    (hlower : ∀ slope vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector (derivative slope vector))
    (first second : SpatialPoint) :
    ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ (flux first - flux second) (first - second) := by
  let direction := first - second
  let path : ℝ → SpatialPoint := fun time => second + time • direction
  let pairing : ℝ → ℝ := fun time => inner ℝ (flux (path time)) direction
  have hpath (time : ℝ) : HasDerivAt path direction time := by
    simpa only [path, id_eq, one_smul] using
      ((hasDerivAt_id time).smul_const direction).const_add second
  have hpairing (time : ℝ) : HasDerivAt pairing
      (inner ℝ (derivative (path time) direction) direction) time := by
    have hchain := (hderivative (path time)).comp_hasDerivAt time (hpath time)
    simpa only [pairing, Function.comp_def, inner_zero_right, zero_add] using
      hchain.inner ℝ (hasDerivAt_const time direction)
  have hcomparison := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv
    (fun time _ => (hpairing time).continuousAt.continuousWithinAt)
    (fun time _ => (hpairing time).differentiableAt.differentiableWithinAt)
    (C := ellipticity * ‖direction‖ ^ 2)
    (fun time _ => by rw [(hpairing time).deriv, real_inner_comm]; exact hlower _ _)
    0 (by simp) 1 (by simp) (by norm_num)
  have hzero : path 0 = second := by simp only [path, zero_smul, add_zero]
  have hone : path 1 = first := by simp only [path, direction, one_smul]; abel
  simpa only [pairing, hzero, hone, direction, sub_zero, mul_one, inner_sub_left] using hcomparison

theorem metricProfileEllipticExtension_strongly_monotone
    (scale : ℝ) (hscale : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (density prescribed : SpatialPoint → ℝ) (threshold : ℝ) (hthreshold : 0 ≤ threshold)
    (point : SpatialPoint) (hdensity : 0 ≤ density point) (ellipticity : ℝ)
    (hbounded : ∀ slope : SpatialPoint, ‖slope‖ ≤ threshold + 1 → ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector
        (fderiv ℝ (metricViscousProfileFlux scale hscale frame density prescribed 0 point) slope vector))
    (first second : SpatialPoint) :
    min ellipticity 1 * ‖first - second‖ ^ 2 ≤ inner ℝ
      (metricProfileEllipticExtension scale hscale frame density prescribed threshold point first -
        metricProfileEllipticExtension scale hscale frame density prescribed threshold point second)
      (first - second) := by
  apply strongly_monotone_of_slope_derivative
    (metricProfileEllipticExtension scale hscale frame density prescribed threshold point)
    (fun slope => metricProfileSlopeDerivative scale hscale frame density prescribed 0 point slope +
      radialSlopeTailDerivative threshold slope)
    (hasFDerivAt_metricProfileEllipticExtension scale hscale frame density prescribed threshold point)
    (min ellipticity 1)
  · intro slope vector
    have h := metricProfileEllipticExtension_slope_lower scale hscale frame density prescribed
      threshold hthreshold point hdensity ellipticity hbounded slope vector
    rwa [(hasFDerivAt_metricProfileEllipticExtension scale hscale frame density prescribed
      threshold point slope).fderiv] at h

theorem metricProfileEllipticExtension_lipschitz_bound
    (scale : ℝ) (hscale : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (density prescribed : SpatialPoint → ℝ) (threshold : ℝ)
    (tailBound : ℝ≥0) (htail : LipschitzWith tailBound (radialSlopeTail threshold))
    (frameBound densityBound : ℝ) (hframeBound : 0 ≤ frameBound) (hdensityBound : 0 ≤ densityBound)
    (point : SpatialPoint) (hframe : ‖frame point‖ ≤ frameBound) (hdensity : |density point| ≤ densityBound)
    (first second : SpatialPoint) :
    ‖metricProfileEllipticExtension scale hscale frame density prescribed threshold point first -
      metricProfileEllipticExtension scale hscale frame density prescribed threshold point second‖ ≤
      (densityBound * (Real.exp 1 + |(0 : ℝ)|) * frameBound ^ 2 + tailBound) * ‖first - second‖ := by
  have hsplit : metricProfileEllipticExtension scale hscale frame density prescribed threshold point first -
      metricProfileEllipticExtension scale hscale frame density prescribed threshold point second =
      (metricViscousProfileFlux scale hscale frame density prescribed 0 point first -
        metricViscousProfileFlux scale hscale frame density prescribed 0 point second) +
      (radialSlopeTail threshold first - radialSlopeTail threshold second) := by
    unfold metricProfileEllipticExtension
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add
    (metricViscousProfileFlux_lipschitz_bound scale hscale frame density prescribed 0 frameBound densityBound
      hframeBound hdensityBound point hframe hdensity first second)
    (htail.norm_sub_le first second)).trans_eq (by ring))

theorem metricProfileEllipticExtension_spatial_difference
    (scale : ℝ) (hscale : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (density prescribed : SpatialPoint → ℝ) (threshold : ℝ)
    (first second slope : SpatialPoint) :
    metricProfileEllipticExtension scale hscale frame density prescribed threshold first slope -
      metricProfileEllipticExtension scale hscale frame density prescribed threshold second slope =
        metricViscousProfileFlux scale hscale frame density prescribed 0 first slope -
          metricViscousProfileFlux scale hscale frame density prescribed 0 second slope := by
  simp only [metricProfileEllipticExtension, add_sub_add_right_eq_sub]

theorem exists_metricProfileEllipticExtension_ellipticity
    (matrix : SpatialPoint → CovariantTensor) (density prescribed : SpatialPoint → ℝ)
    (hmatrix : Continuous matrix) (hdensity : Continuous density) (hprescribed : Continuous prescribed)
    (hsemidefinite : ∀ point, (matrix point).PosSemidef)
    (region : Set SpatialPoint) (hcompact : IsCompact region) (hnonempty : region.Nonempty)
    (hpositive : ∀ point ∈ region, (matrix point).PosDef)
    (hdensityPositive : ∀ point ∈ region, 0 < density point)
    (scale : ℝ) (hscale : 0 < scale) (threshold : ℝ) (hthreshold : 0 ≤ threshold) :
    ∃ ellipticity > (0 : ℝ), ∀ point ∈ region, ∀ first second : SpatialPoint,
      ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ
        (metricProfileEllipticExtension scale hscale (fun other => positiveMatrixFrame (matrix other))
          density prescribed threshold point first -
        metricProfileEllipticExtension scale hscale (fun other => positiveMatrixFrame (matrix other))
          density prescribed threshold point second) (first - second) := by
  obtain ⟨lower, hlower, hderivative⟩ := exists_metric_profile_bounded_slope_ellipticity
    matrix density prescribed hmatrix hdensity hprescribed hsemidefinite region hcompact hnonempty
    hpositive hdensityPositive scale hscale (threshold + 1) (by linarith)
  refine ⟨min lower 1, lt_min hlower (by norm_num), ?_⟩
  intro point hpoint first second
  exact metricProfileEllipticExtension_strongly_monotone scale hscale
    (fun other => positiveMatrixFrame (matrix other)) density prescribed threshold hthreshold point
    (hdensityPositive point hpoint).le lower (hderivative 0 (by norm_num) point hpoint) first second

end

end JSPPenrose.CoupledWarp
