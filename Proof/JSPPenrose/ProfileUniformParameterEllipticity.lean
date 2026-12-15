module

public import JSPPenrose.MetricProfileEllipticExtension
public import Mathlib.Topology.Order.Compact

/-! Common parameter bounds give one ellipticity constant for the profile family. -/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Metric Set
open scoped Topology RealInnerProductSpace

theorem exists_profile_parameter_weight_lower
    (scale : ℝ) (hscale : 0 < scale)
    (valueBound slopeBound : ℝ) (hvalueBound : 0 ≤ valueBound) (hslopeBound : 0 ≤ slopeBound) :
    ∃ lower > (0 : ℝ), ∀ value : ℝ, |value| ≤ valueBound →
      ∀ slope : SpatialPoint, ‖slope‖ ≤ slopeBound →
        lower ≤ fluxWeight (profileLapse scale) (profileHeight scale hscale (value, slope)) slope *
          axialCoefficient (profileLapse scale) (profileHeight scale hscale (value, slope)) slope := by
  let height : ℝ × SpatialPoint → ℝ := profileHeight scale hscale
  let weight : ℝ × SpatialPoint → ℝ := fun pair =>
    fluxWeight (profileLapse scale) (height pair) pair.2 *
      axialCoefficient (profileLapse scale) (height pair) pair.2
  have hheight : Continuous height := (profileHeight_contDiff scale hscale).continuous
  have hlapse : Continuous (fun pair => profileLapse scale (height pair)) :=
    (profileLapse_contDiff scale).continuous.comp hheight
  have hlog : Continuous (fun pair => logarithmicSlope (profileLapse scale) (height pair)) := by
    simpa only [logarithmicSlope_profileLapse, Function.comp_def] using (profileSlope_contDiff scale).continuous.comp hheight
  have hdenominator : Continuous (fun pair : ℝ × SpatialPoint =>
      heightDenominator (profileLapse scale) (height pair) pair.2) :=
    continuous_const.add ((hlapse.pow 2).mul (continuous_snd.norm.pow 2))
  have hresponse : Continuous (fun pair : ℝ × SpatialPoint =>
      heightResponse (profileLapse scale) (height pair) pair.2) :=
    continuous_const.add (hlog.mul (continuous_const.sub
      (hdenominator.inv₀ (fun pair => (heightDenominator_pos _ _ _).ne'))))
  have hweight : Continuous weight :=
    (hlapse.div hdenominator.sqrt
      (fun pair => (Real.sqrt_pos.mpr (heightDenominator_pos _ _ _)).ne')).mul
      (continuous_const.div (hdenominator.mul hresponse)
        (fun pair => mul_ne_zero (heightDenominator_pos _ _ _).ne'
          (heightResponse_pos _ (profileLapse_pos scale) (profileLapse_monotone hscale.le) _ _).ne'))
  let parameters := Icc (-valueBound) valueBound ×ˢ closedBall (0 : SpatialPoint) slopeBound
  have hcompact : IsCompact parameters := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hnonempty : parameters.Nonempty :=
    ⟨(0, 0), ⟨⟨by linarith, hvalueBound⟩, mem_closedBall_self hslopeBound⟩⟩
  obtain ⟨minimum, hminimum, hminimal⟩ := hcompact.exists_isMinOn hnonempty hweight.continuousOn
  have hpositive : 0 < weight minimum :=
    mul_pos (fluxWeight_pos _ (profileLapse_pos scale) _ _)
      (axialCoefficient_pos _ (profileLapse_pos scale) (profileLapse_monotone hscale.le) _ _)
  refine ⟨weight minimum, hpositive, ?_⟩
  intro value hvalue slope hslope
  exact hminimal ⟨abs_le.mp hvalue, by simpa only [mem_closedBall, dist_zero_right] using hslope⟩

theorem exists_uniform_metric_profile_parameter_ellipticity
    (scale : ℝ) (hscale : 0 < scale)
    (valueBound frameBound slopeBound densityLower matrixLower : ℝ)
    (hvalueBound : 0 ≤ valueBound) (hframeBound : 0 ≤ frameBound) (hslopeBound : 0 ≤ slopeBound)
    (hdensityLower : 0 < densityLower) (hmatrixLower : 0 < matrixLower) :
    ∃ ellipticity > (0 : ℝ),
      ∀ (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (density prescribed : SpatialPoint → ℝ)
        (point : SpatialPoint), ‖frame point‖ ≤ frameBound →
        (∀ vector : SpatialPoint, matrixLower * ‖vector‖ ^ 2 ≤ ‖frame point vector‖ ^ 2) →
        densityLower ≤ density point → |prescribed point| ≤ valueBound →
        ∀ viscosity : ℝ, 0 ≤ viscosity → ∀ slope : SpatialPoint, ‖slope‖ ≤ slopeBound →
          ∀ vector : SpatialPoint,
            ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector
              (fderiv ℝ (metricViscousProfileFlux scale hscale frame density prescribed viscosity point)
                slope vector) := by
  obtain ⟨weightLower, hweightLower, hweightBound⟩ := exists_profile_parameter_weight_lower
    scale hscale valueBound (frameBound * slopeBound) hvalueBound (mul_nonneg hframeBound hslopeBound)
  refine ⟨densityLower * weightLower * matrixLower, by positivity, ?_⟩
  intro frame density prescribed point hframe hcoercive hdensity hvalue viscosity hviscosity slope hslope vector
  have hframeSlope : ‖frame point slope‖ ≤ frameBound * slopeBound :=
    ((frame point).le_opNorm slope).trans
      (mul_le_mul hframe hslope (norm_nonneg _) hframeBound)
  let height := profileHeight scale hscale (prescribed point, frame point slope)
  have hweight := hweightBound (prescribed point) hvalue (frame point slope) hframeSlope
  have hweightPositive := fluxWeight_pos (profileLapse scale) (profileLapse_pos scale) height (frame point slope)
  have hprincipal := (coupledPrincipal_quadratic_bounds (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) height (frame point slope) (frame point vector)).1
  have hnonlinear := mul_le_mul_of_nonneg_left hprincipal hweightPositive.le
  have htotal := mul_le_mul_of_nonneg_left
    (hnonlinear.trans (le_add_of_nonneg_right (mul_nonneg hviscosity (sq_nonneg ‖frame point vector‖))))
    (hdensityLower.le.trans hdensity)
  have hcoefficient : densityLower * weightLower ≤ density point *
      (fluxWeight (profileLapse scale) height (frame point slope) *
        axialCoefficient (profileLapse scale) height (frame point slope)) :=
    mul_le_mul hdensity hweight hweightLower.le (hdensityLower.le.trans hdensity)
  rw [(hasFDerivAt_metricViscousProfileFlux scale hscale frame density prescribed viscosity point slope).fderiv]
  calc
    (densityLower * weightLower * matrixLower) * ‖vector‖ ^ 2 =
        (densityLower * weightLower) * (matrixLower * ‖vector‖ ^ 2) := by ring
    _ ≤ (densityLower * weightLower) * ‖frame point vector‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (hcoercive vector) (mul_nonneg hdensityLower.le hweightLower.le)
    _ ≤ (density point * (fluxWeight (profileLapse scale) height (frame point slope) *
        axialCoefficient (profileLapse scale) height (frame point slope))) * ‖frame point vector‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcoefficient (sq_nonneg _)
    _ = density point * (fluxWeight (profileLapse scale) height (frame point slope) *
        (axialCoefficient (profileLapse scale) height (frame point slope) * ‖frame point vector‖ ^ 2)) := by ring
    _ ≤ density point * (fluxWeight (profileLapse scale) height (frame point slope) *
        inner ℝ (frame point vector)
          (coupledPrincipal (profileLapse scale) height (frame point slope) (frame point vector)) +
            viscosity * ‖frame point vector‖ ^ 2) := htotal
    _ = inner ℝ vector
        (metricProfileSlopeDerivative scale hscale frame density prescribed viscosity point slope vector) := by
      simp only [metricProfileSlopeDerivative, smul_apply,
        ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_add_right,
        real_inner_self_eq_norm_sq, height]

theorem exists_uniform_metric_profile_tail_ellipticity
    (scale : ℝ) (hscale : 0 < scale)
    (valueBound frameBound threshold densityLower matrixLower : ℝ)
    (hvalueBound : 0 ≤ valueBound) (hframeBound : 0 ≤ frameBound) (hthreshold : 0 ≤ threshold)
    (hdensityLower : 0 < densityLower) (hmatrixLower : 0 < matrixLower) :
    ∃ ellipticity > (0 : ℝ),
      ∀ (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (density prescribed : SpatialPoint → ℝ)
        (point : SpatialPoint), ‖frame point‖ ≤ frameBound →
        (∀ vector : SpatialPoint, matrixLower * ‖vector‖ ^ 2 ≤ ‖frame point vector‖ ^ 2) →
        densityLower ≤ density point → |prescribed point| ≤ valueBound →
        ∀ first second : SpatialPoint,
          ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ
            (metricProfileEllipticExtension scale hscale frame density prescribed threshold point first -
              metricProfileEllipticExtension scale hscale frame density prescribed threshold point second)
            (first - second) := by
  obtain ⟨ellipticity, hellipticity, hbounded⟩ := exists_uniform_metric_profile_parameter_ellipticity
    scale hscale valueBound frameBound (threshold + 1) densityLower matrixLower
      hvalueBound hframeBound (by linarith) hdensityLower hmatrixLower
  refine ⟨min ellipticity 1, lt_min hellipticity (by norm_num), ?_⟩
  intro frame density prescribed point hframe hcoercive hdensity hvalue first second
  exact metricProfileEllipticExtension_strongly_monotone scale hscale frame density prescribed threshold
    hthreshold point (hdensityLower.le.trans hdensity) ellipticity
    (hbounded frame density prescribed point hframe hcoercive hdensity hvalue 0 le_rfl) first second

end

end JSPPenrose.CoupledWarp
