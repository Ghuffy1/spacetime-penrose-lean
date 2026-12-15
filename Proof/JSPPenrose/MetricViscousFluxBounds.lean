module

public import JSPPenrose.ProfileSpatialVariation
public import JSPPenrose.CoupledMetricFlux

/-! Uniform slope and spatial estimates for the actual metric-viscosity profile flux. -/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Set
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def metricViscousProfileFlux (scale : ℝ) (hscale : 0 < scale)
    (frame : V → V →L[ℝ] V) (density prescribed : V → ℝ) (viscosity : ℝ)
    (point slope : V) : V :=
  density point • (frame point).adjoint
    (viscousProfileFlux scale hscale viscosity (prescribed point) (frame point slope))

theorem metricViscousProfileFlux_continuous (scale : ℝ) (hscale : 0 < scale)
    (frame : V → V →L[ℝ] V) (hframe : Continuous frame)
    (density prescribed : V → ℝ) (hdensity : Continuous density)
    (hprescribed : Continuous prescribed) (viscosity : ℝ) :
    Continuous (fun pair : V × V =>
      metricViscousProfileFlux scale hscale frame density prescribed viscosity pair.1 pair.2) := by
  have hprofile := (profileSpatialFlux_continuous scale hscale prescribed hprescribed).comp
    (continuous_fst.prodMk ((hframe.comp continuous_fst).clm_apply continuous_snd))
  have hlinear : Continuous (fun pair : V × V => viscosity • frame pair.1 pair.2) :=
    ((hframe.comp continuous_fst).clm_apply continuous_snd).const_smul viscosity
  have hadjoint : Continuous (fun pair : V × V => (frame pair.1).adjoint) := ContinuousLinearMap.adjoint.continuous.comp (hframe.comp continuous_fst)
  exact (hdensity.comp continuous_fst).smul (hadjoint.clm_apply (hprofile.add hlinear))

theorem metricViscousProfileFlux_eq (scale : ℝ) (hscale : 0 < scale)
    (frame : V → V →L[ℝ] V) (density prescribed : V → ℝ) (viscosity : ℝ)
    (point slope : V) :
    metricViscousProfileFlux scale hscale frame density prescribed viscosity point slope =
      metricProfileFlux scale hscale frame density prescribed point slope +
        viscosity • (density point • (frame point).adjoint (frame point slope)) := by
  simp only [metricViscousProfileFlux, viscousProfileFlux, metricProfileFlux,
    profileSpatialFlux, map_add, map_smul, smul_add]
  rw [smul_comm (density point) viscosity]

theorem metricViscousProfileFlux_zero (scale : ℝ) (hscale : 0 < scale)
    (frame : V → V →L[ℝ] V) (density prescribed : V → ℝ) (viscosity : ℝ) (point : V) :
    metricViscousProfileFlux scale hscale frame density prescribed viscosity point 0 = 0 := by
  simp only [metricViscousProfileFlux, map_zero, viscousProfileFlux_zero, smul_zero]

theorem metricViscousProfileFlux_strongly_monotone (scale : ℝ) (hscale : 0 < scale)
    (frame : V → V →L[ℝ] V) (density prescribed : V → ℝ)
    (viscosity densityLower matrixLower : ℝ) (hviscosity : 0 ≤ viscosity)
    (hdensityLower : 0 ≤ densityLower) (point : V) (hdensity : densityLower ≤ density point)
    (hframe : ∀ vector, matrixLower * ‖vector‖ ^ 2 ≤ ‖frame point vector‖ ^ 2)
    (first second : V) :
    (densityLower * viscosity * matrixLower) * ‖first - second‖ ^ 2 ≤
      inner ℝ
        (metricViscousProfileFlux scale hscale frame density prescribed viscosity point first -
          metricViscousProfileFlux scale hscale frame density prescribed viscosity point second)
        (first - second) := by
  have hdensityNonnegative := hdensityLower.trans hdensity
  have hmono := profileSpatialFlux_monotone scale hscale prescribed point
    (frame point first) (frame point second)
  have hnorm := hframe (first - second)
  have hformula : inner ℝ
      (metricViscousProfileFlux scale hscale frame density prescribed viscosity point first -
        metricViscousProfileFlux scale hscale frame density prescribed viscosity point second)
      (first - second) = density point *
        (inner ℝ
          (profileSpatialFlux scale hscale prescribed point (frame point first) -
            profileSpatialFlux scale hscale prescribed point (frame point second))
          (frame point (first - second)) + viscosity * ‖frame point (first - second)‖ ^ 2) := by
    simp only [metricViscousProfileFlux, viscousProfileFlux, profileSpatialFlux,
      ← smul_sub, ← map_sub, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    rw [add_sub_add_comm, ← smul_sub, ← map_sub, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
  rw [← map_sub] at hmono
  rw [hformula]
  have hsecond := mul_le_mul_of_nonneg_right hdensity
    (mul_nonneg hviscosity (sq_nonneg ‖frame point (first - second)‖))
  have hscaled := mul_nonneg hdensityNonnegative hmono
  have hnormLower := mul_le_mul_of_nonneg_left hnorm (mul_nonneg hdensityLower hviscosity)
  nlinarith only [hnormLower, hsecond, hscaled]

theorem metricViscousProfileFlux_lipschitz_bound (scale : ℝ) (hscale : 0 < scale)
    (frame : V → V →L[ℝ] V) (density prescribed : V → ℝ) (viscosity : ℝ)
    (frameBound densityBound : ℝ) (hframeBound : 0 ≤ frameBound) (hdensityBound : 0 ≤ densityBound)
    (point : V) (hframe : ‖frame point‖ ≤ frameBound) (hdensity : |density point| ≤ densityBound)
    (first second : V) :
    ‖metricViscousProfileFlux scale hscale frame density prescribed viscosity point first -
        metricViscousProfileFlux scale hscale frame density prescribed viscosity point second‖ ≤
      (densityBound * (Real.exp 1 + |viscosity|) * frameBound ^ 2) * ‖first - second‖ := by
  have hflux := viscousProfileFlux_lipschitz scale hscale viscosity (prescribed point)
    (frame point first) (frame point second)
  rw [← map_sub] at hflux
  have hframeDifference : ‖frame point (first - second)‖ ≤ frameBound * ‖first - second‖ :=
    ((frame point).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hframe (norm_nonneg _))
  rw [metricViscousProfileFlux, metricViscousProfileFlux, ← smul_sub, ← map_sub,
    norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ densityBound * (‖(frame point).adjoint‖ *
        ‖viscousProfileFlux scale hscale viscosity (prescribed point) (frame point first) -
          viscousProfileFlux scale hscale viscosity (prescribed point) (frame point second)‖) :=
      mul_le_mul hdensity ((frame point).adjoint.le_opNorm _) (norm_nonneg _) hdensityBound
    _ ≤ densityBound * (frameBound *
        ((Real.exp 1 + |viscosity|) * (frameBound * ‖first - second‖))) := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hframe
          (hflux.trans (mul_le_mul_of_nonneg_left hframeDifference (by positivity)))
          (norm_nonneg _) hframeBound) hdensityBound
    _ = _ := by ring

theorem metricViscousProfileFlux_spatial_bound (scale : ℝ) (hscale : 0 < scale)
    (frame : V → V →L[ℝ] V) (density prescribed : V → ℝ) (viscosity : ℝ)
    (frameBound densityBound frameLip densityLip prescribedLip : ℝ)
    (hframeBound : 0 ≤ frameBound) (hdensityBound : 0 ≤ densityBound)
    (hframeLip : 0 ≤ frameLip) (hdensityLip : 0 ≤ densityLip) (hprescribedLip : 0 ≤ prescribedLip)
    (first second : V)
    (hfirst : ‖frame first‖ ≤ frameBound) (hsecond : ‖frame second‖ ≤ frameBound)
    (hfirstDensity : |density first| ≤ densityBound)
    (hframeDifference : ‖frame first - frame second‖ ≤ frameLip * ‖first - second‖)
    (hdensityDifference : |density first - density second| ≤ densityLip * ‖first - second‖)
    (hprescribedDifference : |prescribed first - prescribed second| ≤ prescribedLip * ‖first - second‖)
    (slope : V) :
    ‖metricViscousProfileFlux scale hscale frame density prescribed viscosity first slope -
        metricViscousProfileFlux scale hscale frame density prescribed viscosity second slope‖ ≤
      (densityBound * (2 * (Real.exp 1 + |viscosity|) * frameBound * frameLip +
        scale * Real.exp 1 * prescribedLip * frameBound ^ 2) +
          densityLip * (Real.exp 1 + |viscosity|) * frameBound ^ 2) *
        ‖first - second‖ * ‖slope‖ := by
  let left := viscousProfileFlux scale hscale viscosity (prescribed first) (frame first slope)
  let right := viscousProfileFlux scale hscale viscosity (prescribed second) (frame second slope)
  have hframeSlope (point : V) (hpoint : ‖frame point‖ ≤ frameBound) :
      ‖frame point slope‖ ≤ frameBound * ‖slope‖ :=
    ((frame point).le_opNorm slope).trans (mul_le_mul_of_nonneg_right hpoint (norm_nonneg _))
  have hright : ‖right‖ ≤ (Real.exp 1 + |viscosity|) * frameBound * ‖slope‖ := by
    calc
      _ ≤ (Real.exp 1 + |viscosity|) * ‖frame second slope‖ :=
        viscousProfileFlux_norm_le scale hscale viscosity (prescribed second) (frame second slope)
      _ ≤ (Real.exp 1 + |viscosity|) * (frameBound * ‖slope‖) :=
        mul_le_mul_of_nonneg_left (hframeSlope second hsecond) (by positivity)
      _ = _ := by ring
  have hfluxDifference : ‖left - right‖ ≤
      ((Real.exp 1 + |viscosity|) * frameLip +
        scale * Real.exp 1 * frameBound * prescribedLip) * ‖first - second‖ * ‖slope‖ := by
    let middle := viscousProfileFlux scale hscale viscosity (prescribed first) (frame second slope)
    have hinput := viscousProfileFlux_lipschitz scale hscale viscosity (prescribed first)
      (frame first slope) (frame second slope)
    have hvalue := viscousProfileFlux_prescribed_difference scale hscale viscosity
      (prescribed first) (prescribed second) (frame second slope)
    have hinputDifference : ‖frame first slope - frame second slope‖ ≤
        frameLip * ‖first - second‖ * ‖slope‖ := by
      rw [← ContinuousLinearMap.sub_apply]
      exact ((frame first - frame second).le_opNorm slope).trans
        (mul_le_mul_of_nonneg_right hframeDifference (norm_nonneg _))
    calc
      ‖left - right‖ ≤ ‖left - middle‖ + ‖middle - right‖ :=
        norm_sub_le_norm_sub_add_norm_sub left middle right
      _ ≤ (Real.exp 1 + |viscosity|) * (frameLip * ‖first - second‖ * ‖slope‖) +
          (scale * Real.exp 1) * (frameBound * ‖slope‖) * (prescribedLip * ‖first - second‖) := by
        apply add_le_add
        · exact hinput.trans
            (mul_le_mul_of_nonneg_left hinputDifference (by positivity))
        · exact hvalue.trans (mul_le_mul
            (mul_le_mul_of_nonneg_left (hframeSlope second hsecond) (by positivity))
            hprescribedDifference (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hsplit : metricViscousProfileFlux scale hscale frame density prescribed viscosity first slope -
      metricViscousProfileFlux scale hscale frame density prescribed viscosity second slope =
      density first • ((frame first).adjoint (left - right) +
        ((frame first).adjoint - (frame second).adjoint) right) +
          (density first - density second) • (frame second).adjoint right := by
    simp only [metricViscousProfileFlux, left, right, map_sub, ContinuousLinearMap.sub_apply,
      smul_add, sub_smul, smul_sub]
    abel
  have hadjoint : ‖(frame first).adjoint - (frame second).adjoint‖ = ‖frame first - frame second‖ := by
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
  rw [hsplit]
  calc
    _ ≤ |density first| * (‖frame first‖ * ‖left - right‖ +
        ‖frame first - frame second‖ * ‖right‖) +
          |density first - density second| * (‖frame second‖ * ‖right‖) := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (norm_add_le _ _).trans (add_le_add
          (by simpa only [ContinuousLinearMap.adjoint.norm_map] using
            ((frame first).adjoint.le_opNorm (left - right)))
          (by simpa only [hadjoint] using
            (((frame first).adjoint - (frame second).adjoint).le_opNorm right)))
      · exact mul_le_mul_of_nonneg_left
          (by simpa only [ContinuousLinearMap.adjoint.norm_map] using
            ((frame second).adjoint.le_opNorm right)) (abs_nonneg _)
    _ ≤ densityBound * (frameBound *
        (((Real.exp 1 + |viscosity|) * frameLip + scale * Real.exp 1 * frameBound * prescribedLip) *
          ‖first - second‖ * ‖slope‖) +
        (frameLip * ‖first - second‖) * ((Real.exp 1 + |viscosity|) * frameBound * ‖slope‖)) +
          (densityLip * ‖first - second‖) * (frameBound *
            ((Real.exp 1 + |viscosity|) * frameBound * ‖slope‖)) := by
      apply add_le_add
      · apply mul_le_mul hfirstDensity _ (by positivity) hdensityBound
        exact add_le_add
          (mul_le_mul hfirst hfluxDifference (norm_nonneg _) hframeBound)
          (mul_le_mul hframeDifference hright (norm_nonneg _) (by positivity))
      · apply mul_le_mul hdensityDifference _ (by positivity) (by positivity)
        exact mul_le_mul hsecond hright (norm_nonneg _) hframeBound
    _ = _ := by ring

end

end JSPPenrose.CoupledWarp
