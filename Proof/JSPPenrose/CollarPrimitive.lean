module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
The time primitive defining the horizontal collar factor. Its first and second
spatial derivatives are obtained by differentiating the actual interval
integral. The fixed-interval representation proves joint smoothness.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval ContDiff

variable {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def timePrimitive (integrand : ℝ → E → F) (time : ℝ) (point : E) : F :=
  ∫ parameter in (0 : ℝ)..time, integrand parameter point

theorem horizontal_fderiv_smooth (integrand : P → E → F)
    (hsmooth : ContDiff ℝ ∞ (Function.uncurry integrand)) :
    ContDiff ℝ ∞ (fun pair : P × E => fderiv ℝ (integrand pair.1) pair.2) := by
  have hfamily : ContDiff ℝ ∞
      (fun pair : (P × E) × E => integrand pair.1.1 pair.2) :=
    hsmooth.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  exact hfamily.fderiv contDiff_snd (by simp)

theorem timePrimitive_fixed_interval (integrand : ℝ → E → F) (time : ℝ) (point : E) :
    timePrimitive integrand time point =
      time • ∫ parameter in (0 : ℝ)..1, integrand (time * parameter) point := by
  symm
  simpa only [timePrimitive, mul_zero, mul_one] using
    intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun parameter => integrand parameter point) time

theorem timePrimitive_smooth (integrand : ℝ → E → F)
    (hsmooth : ContDiff ℝ ∞ (Function.uncurry integrand)) :
    ContDiff ℝ ∞ (fun pair : ℝ × E => timePrimitive integrand pair.1 pair.2) := by
  have hrescaled : ContDiff ℝ ∞
      (fun pair : (ℝ × E) × ℝ => integrand (pair.1.1 * pair.2) pair.1.2) :=
    hsmooth.comp (((contDiff_fst.fst).mul contDiff_snd).prodMk contDiff_fst.snd)
  have hintegral : ContDiff ℝ ∞ (fun pair : ℝ × E =>
      ∫ parameter in (0 : ℝ)..1, integrand (pair.1 * parameter) pair.2) :=
    hrescaled.parametric_intervalIntegral
  have hidentity : (fun pair : ℝ × E => timePrimitive integrand pair.1 pair.2) =
      (fun pair : ℝ × E => pair.1 •
        ∫ parameter in (0 : ℝ)..1, integrand (pair.1 * parameter) pair.2) :=
    funext (fun pair => timePrimitive_fixed_interval integrand pair.1 pair.2)
  rw [hidentity]
  exact contDiff_fst.smul hintegral

theorem fderiv_timePrimitive (integrand : ℝ → E → F)
    (hsmooth : ContDiff ℝ ∞ (Function.uncurry integrand)) (time : ℝ) (point : E) :
    fderiv ℝ (timePrimitive integrand time) point =
      ∫ parameter in (0 : ℝ)..time, fderiv ℝ (integrand parameter) point := by
  have hswapped : ContDiff ℝ 1 (fun pair : E × ℝ => integrand pair.2 pair.1) :=
    (hsmooth.comp (contDiff_snd.prodMk contDiff_fst)).of_le (by simp)
  have hderivative := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := fun point parameter => integrand parameter point)
    (x₀ := point) (u := univ) (a := 0) (b := time) univ_mem hswapped.contDiffOn
  exact hderivative.fderiv

theorem second_fderiv_timePrimitive (integrand : ℝ → E → F)
    (hsmooth : ContDiff ℝ ∞ (Function.uncurry integrand)) (time : ℝ) (point : E) :
    fderiv ℝ (fderiv ℝ (timePrimitive integrand time)) point =
      ∫ parameter in (0 : ℝ)..time, fderiv ℝ (fderiv ℝ (integrand parameter)) point := by
  have hfirst : fderiv ℝ (timePrimitive integrand time) =
      timePrimitive (fun parameter point => fderiv ℝ (integrand parameter) point) time :=
    funext (fun point => fderiv_timePrimitive integrand hsmooth time point)
  rw [hfirst]
  exact fderiv_timePrimitive (fun parameter point => fderiv ℝ (integrand parameter) point)
    (horizontal_fderiv_smooth integrand hsmooth) time point

theorem timePrimitive_hasDerivAt (integrand : ℝ → E → F)
    (hsmooth : ContDiff ℝ ∞ (Function.uncurry integrand)) (time : ℝ) (point : E) :
    HasDerivAt (fun other => timePrimitive integrand other point)
      (integrand time point) time := by
  have hcontinuous : Continuous (fun parameter => integrand parameter point) :=
    hsmooth.continuous.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hcontinuous.intervalIntegrable 0 time)
    hcontinuous.stronglyMeasurable.stronglyMeasurableAtFilter hcontinuous.continuousAt

theorem timePrimitive_zero (integrand : ℝ → E → F) (point : E) :
    timePrimitive integrand 0 point = 0 := by
  simp only [timePrimitive, intervalIntegral.integral_same]

end

end JSPPenrose.CollarConstraint
