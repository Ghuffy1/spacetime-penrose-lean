module

public import JSPPenrose.CoupledLapseProfile
public import JSPPenrose.CoupledHeightDerivative

/-!
The prescribed smooth lapse determines a unique global implicit height.
The same chosen height is smooth and has the computed first derivative.
-/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Set
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

set_option linter.unusedSectionVars false in
private theorem profileHeight_existsUnique (scale : ℝ) (hscale : 0 < scale)
    (point : ℝ × V) :
    ∃! height, heightResidual (profileLapse scale) (‖point.2‖ ^ 2) height = point.1 :=
  existsUnique_implicitHeight (profileLapse scale) (profileLapse_contDiff scale).continuous
    (fun height => (profileLapse_pos scale height).le) (profileLapse_monotone hscale.le)
    (Real.exp 1) (Real.exp_pos 1).le (profileLapse_le_exp_one hscale)
    point.1 (‖point.2‖ ^ 2) (sq_nonneg _)

def profileHeight (scale : ℝ) (hscale : 0 < scale) (point : ℝ × V) : ℝ :=
  Classical.choose (existsUnique_implicitHeight (profileLapse scale) (profileLapse_contDiff scale).continuous
    (fun height => (profileLapse_pos scale height).le) (profileLapse_monotone hscale.le)
    (Real.exp 1) (Real.exp_pos 1).le (profileLapse_le_exp_one hscale)
    point.1 (‖point.2‖ ^ 2) (sq_nonneg _))

theorem profileHeight_equation (scale : ℝ) (hscale : 0 < scale) (point : ℝ × V) :
    heightResidual (profileLapse scale) (‖point.2‖ ^ 2) (profileHeight scale hscale point) = point.1 :=
  (Classical.choose_spec (profileHeight_existsUnique scale hscale point)).1

theorem profileHeight_unique (scale : ℝ) (hscale : 0 < scale) (point : ℝ × V)
    {height : ℝ}
    (hequation : heightResidual (profileLapse scale) (‖point.2‖ ^ 2) height = point.1) :
    height = profileHeight scale hscale point :=
  (Classical.choose_spec (profileHeight_existsUnique scale hscale point)).2 height hequation

theorem profileHeight_contDiff (scale : ℝ) (hscale : 0 < scale) :
    ContDiff ℝ ∞ (profileHeight (V := V) scale hscale) :=
  (implicitHeight_regular (profileLapse scale) (profileLapse_contDiff scale)
    (profileLapse_pos scale) (profileLapse_monotone hscale.le)
    (profileHeight scale hscale) (profileHeight_equation scale hscale)).1

theorem profileHeight_hasFDerivAt (scale : ℝ) (hscale : 0 < scale) (point : ℝ × V) :
    HasFDerivAt (profileHeight scale hscale)
      (implicitHeightDerivative (profileLapse scale) (profileHeight scale hscale point) point.2) point :=
  (implicitHeight_regular (profileLapse scale) (profileLapse_contDiff scale)
    (profileLapse_pos scale) (profileLapse_monotone hscale.le)
    (profileHeight scale hscale) (profileHeight_equation scale hscale)).2 point

theorem profileHeight_bounds (scale : ℝ) (hscale : 0 < scale) (point : ℝ × V) :
    profileHeight scale hscale point ∈
      Icc (point.1 - Real.log (1 + Real.exp 1 ^ 2 * ‖point.2‖ ^ 2) / 8) point.1 :=
  implicitHeight_interval_of_equation (profileLapse scale)
    (fun height => (profileLapse_pos scale height).le) (Real.exp 1) (Real.exp_pos 1).le
    (profileLapse_le_exp_one hscale) (sq_nonneg _) (profileHeight_equation scale hscale point)

theorem profileHeight_zero_slope (scale : ℝ) (hscale : 0 < scale) (target : ℝ) :
    profileHeight scale hscale (target, (0 : V)) = target := by
  have hequation : heightResidual (profileLapse scale) (‖(0 : V)‖ ^ 2) target = target := by
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      implicitHeight_at_zero (profileLapse scale) target
  exact (profileHeight_unique scale hscale (target, (0 : V)) hequation).symm

theorem logarithmicSlope_profileLapse (scale : ℝ) (height : ℝ) :
    logarithmicSlope (profileLapse scale) height = profileSlope scale height := by
  unfold logarithmicSlope
  rw [(profileLapse_hasDerivAt scale height).deriv]
  exact mul_div_cancel_left₀ _ (profileLapse_pos scale height).ne'

end

end JSPPenrose.CoupledWarp
