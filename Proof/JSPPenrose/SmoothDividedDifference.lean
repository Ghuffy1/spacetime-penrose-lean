module

public import JSPPenrose.CollarPrimitive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
A smooth tensor-valued function vanishing at time zero has a smooth
divided difference. Its integral representation includes time zero.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def smoothDividedDifference (function : ℝ → E → F) (time : ℝ) (point : E) : F :=
  ∫ parameter in (0 : ℝ)..1, deriv (fun other => function other point) (parameter * time)

theorem smoothDividedDifference_smooth (function : ℝ → E → F)
    (hsmooth : ContDiff ℝ ∞ (Function.uncurry function)) :
    ContDiff ℝ ∞ (fun pair : ℝ × E => smoothDividedDifference function pair.1 pair.2) := by
  have hpartial := horizontal_fderiv_smooth (fun point time => function time point)
    (hsmooth.comp (contDiff_snd.prodMk contDiff_fst))
  have hderivative : ContDiff ℝ ∞
      (fun pair : ℝ × E => deriv (fun other => function other pair.2) pair.1) := by
    have h := hpartial.comp (contDiff_snd.prodMk contDiff_fst)
    simpa only [deriv, Function.comp_apply] using h.clm_apply
      (show ContDiff ℝ ∞ (fun _ : ℝ × E => (1 : ℝ)) from contDiff_const)
  have hrescaled : ContDiff ℝ ∞
      (fun pair : (ℝ × E) × ℝ => deriv (fun other => function other pair.1.2)
        (pair.2 * pair.1.1)) :=
    hderivative.comp ((contDiff_snd.mul contDiff_fst.fst).prodMk contDiff_fst.snd)
  exact hrescaled.parametric_intervalIntegral

theorem time_smul_smoothDividedDifference (function : ℝ → E → F)
    (hsmooth : ContDiff ℝ ∞ (Function.uncurry function)) (time : ℝ) (point : E) :
    time • smoothDividedDifference function time point = function time point - function 0 point := by
  have htime : ContDiff ℝ ∞ (fun other => function other point) :=
    hsmooth.comp (contDiff_id.prodMk contDiff_const)
  have hderivative : Continuous (deriv (fun other => function other point)) :=
    htime.continuous_deriv (by simp)
  have hpathDerivative (parameter : ℝ) :
      HasDerivAt (fun other => function (other * time) point)
        (time • deriv (fun other => function other point) (parameter * time)) parameter := by
    simpa only [Function.comp_apply, id_eq, one_mul] using!
      ((htime.differentiable (by simp) (parameter * time)).hasDerivAt.scomp parameter
        ((hasDerivAt_id parameter).mul_const time))
  have hintegrable : IntervalIntegrable
      (fun parameter => time • deriv (fun other => function other point) (parameter * time)) volume 0 1 :=
    (continuous_const.smul (hderivative.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun parameter _ => hpathDerivative parameter) hintegrable
  rw [intervalIntegral.integral_smul] at h
  simpa only [smoothDividedDifference, one_mul, zero_mul] using h

theorem time_smul_smoothDividedDifference_of_zero (function : ℝ → E → F)
    (hsmooth : ContDiff ℝ ∞ (Function.uncurry function)) (hzero : ∀ point, function 0 point = 0)
    (time : ℝ) (point : E) :
    time • smoothDividedDifference function time point = function time point := by
  simpa only [hzero point, sub_zero] using time_smul_smoothDividedDifference function hsmooth time point

theorem smoothDividedDifference_zero (function : ℝ → E → F) (point : E) :
    smoothDividedDifference function 0 point = deriv (fun other => function other point) 0 := by
  simp [smoothDividedDifference]

end

end JSPPenrose.CollarConstraint
