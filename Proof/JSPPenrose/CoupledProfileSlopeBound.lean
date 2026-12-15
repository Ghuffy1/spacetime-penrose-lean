module

public import JSPPenrose.CoupledLapseProfile
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
The derivative of the actual logarithmic slope profile has a global
bound. The smooth transition factors through projection onto [0,1].
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Set
open scoped ContDiff NNReal

theorem exists_smoothTransition_derivative_bound :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ point : ℝ, |deriv Real.smoothTransition point| ≤ bound := by
  have hsmooth : ContDiffOn ℝ 1 Real.smoothTransition (Icc (0 : ℝ) 1) :=
    Real.smoothTransition.contDiff.contDiffOn
  obtain ⟨constant, hconstant⟩ := hsmooth.exists_lipschitzOnWith (by norm_num)
    (convex_Icc 0 1) isCompact_Icc
  have hglobal : LipschitzWith constant Real.smoothTransition := by
    apply LipschitzWith.of_dist_le_mul
    intro first second
    have h := hconstant.dist_le_mul
      (projIcc 0 1 zero_le_one first) (projIcc 0 1 zero_le_one first).property
      (projIcc 0 1 zero_le_one second) (projIcc 0 1 zero_le_one second).property
    have hprojection := (LipschitzWith.projIcc zero_le_one).dist_le_mul first second
    have hdist : dist (projIcc 0 1 zero_le_one first : ℝ) (projIcc 0 1 zero_le_one second : ℝ) ≤
        dist first second := by
      change dist (projIcc 0 1 zero_le_one first) (projIcc 0 1 zero_le_one second) ≤ _
      simpa only [NNReal.coe_one, one_mul] using hprojection
    simpa only [Real.smoothTransition.projIcc] using
      h.trans (mul_le_mul_of_nonneg_left hdist constant.2)
  refine ⟨constant, constant.2, fun point => ?_⟩
  simpa only [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitz (x₀ := point) hglobal)

theorem exists_profileSlope_derivative_bound (scale : ℝ) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ height : ℝ, |deriv (profileSlope scale) height| ≤ bound := by
  obtain ⟨bound, hbound, htransition⟩ := exists_smoothTransition_derivative_bound
  refine ⟨scale ^ 2 * bound, mul_nonneg (sq_nonneg scale) hbound, ?_⟩
  intro height
  have hlinear : HasDerivAt (fun other : ℝ => scale * other) scale height := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id height).const_mul scale
  have hsmooth : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have htransitionDerivative :=
    ((hsmooth.differentiable one_ne_zero (scale * height)).hasDerivAt).comp
      height hlinear
  have hprofile := (htransitionDerivative.const_sub 1).const_mul scale
  have hderivative : deriv (profileSlope scale) height =
      -(scale ^ 2) * deriv Real.smoothTransition (scale * height) := by
    have h := hprofile.deriv
    change deriv (profileSlope scale) height = _ at h
    rw [h]
    ring
  rw [hderivative, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg scale)]
  exact mul_le_mul_of_nonneg_left (htransition (scale * height)) (sq_nonneg scale)

end

end JSPPenrose.CoupledWarp
