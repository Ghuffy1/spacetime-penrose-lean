module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
Uniform derivative limits on a convex set give derivatives within that
set, including its boundary. Applying the result twice proves C2
regularity of a limit from convergence of its first two derivatives.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter Metric Set
open scoped Topology ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasFDerivWithinAt_of_uniform_derivative_limit
    {region : Set E} (hconvex : Convex ℝ region)
    {sequence : ℕ → E → F} {derivatives : ℕ → E → E →L[ℝ] F}
    {limit : E → F} {derivative : E → E →L[ℝ] F}
    (hdifferentiable : ∀ index point, point ∈ region →
      HasFDerivWithinAt (sequence index) (derivatives index point) region point)
    (hfunction : ∀ point ∈ region, Tendsto (fun index => sequence index point) atTop (𝓝 (limit point)))
    (hderivatives : TendstoUniformlyOn derivatives derivative atTop region)
    (hcontinuous : ContinuousOn derivative region)
    {point : E} (hpoint : point ∈ region) :
    HasFDerivWithinAt limit (derivative point) region point := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro epsilon hepsilon
  obtain ⟨radius, hradius, hvariation⟩ := Metric.continuousWithinAt_iff.mp
    (hcontinuous point hpoint) (epsilon / 2) (by positivity)
  have huniform := Metric.tendstoUniformlyOn_iff.mp hderivatives
    (epsilon / 2) (by positivity)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds point hradius)] with other hother hnear
  have hbound : ∀ᶠ index in atTop,
      ‖sequence index other - sequence index point - derivative point (other - point)‖ ≤
        epsilon * ‖other - point‖ := by
    filter_upwards [huniform] with index hindex
    apply Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (s := region ∩ ball point radius)
      (fun candidate hcandidate => (hdifferentiable index candidate hcandidate.1).mono inter_subset_left)
      (fun candidate hcandidate => ?_)
      (hconvex.inter (convex_ball point radius))
      ⟨hpoint, mem_ball_self hradius⟩ ⟨hother, hnear⟩
    calc
      ‖derivatives index candidate - derivative point‖ ≤
          ‖derivatives index candidate - derivative candidate‖ +
            ‖derivative candidate - derivative point‖ := by
        rw [show derivatives index candidate - derivative point =
          (derivatives index candidate - derivative candidate) +
            (derivative candidate - derivative point) by abel]
        exact norm_add_le _ _
      _ ≤ epsilon / 2 + epsilon / 2 := by
        apply add_le_add
        · simpa only [dist_eq_norm, norm_sub_rev] using (hindex candidate hcandidate.1).le
        · simpa only [dist_eq_norm] using (hvariation hcandidate.1 hcandidate.2).le
      _ = epsilon := add_halves epsilon
  exact le_of_tendsto (((hfunction other hother).sub (hfunction point hpoint)).sub
    tendsto_const_nhds).norm hbound

theorem contDiffOn_two_of_uniform_derivative_limits
    {region : Set E} (hconvex : Convex ℝ region) (hunique : UniqueDiffOn ℝ region)
    {sequence : ℕ → E → F} {first : ℕ → E → E →L[ℝ] F}
    {second : ℕ → E → E →L[ℝ] E →L[ℝ] F}
    {limit : E → F} {limitFirst : E → E →L[ℝ] F}
    {limitSecond : E → E →L[ℝ] E →L[ℝ] F}
    (hfirst : ∀ index point, point ∈ region →
      HasFDerivWithinAt (sequence index) (first index point) region point)
    (hsecond : ∀ index point, point ∈ region →
      HasFDerivWithinAt (first index) (second index point) region point)
    (hfunctionLimit : ∀ point ∈ region,
      Tendsto (fun index => sequence index point) atTop (𝓝 (limit point)))
    (hfirstLimit : TendstoUniformlyOn first limitFirst atTop region)
    (hsecondLimit : TendstoUniformlyOn second limitSecond atTop region)
    (hfirstContinuous : ContinuousOn limitFirst region)
    (hsecondContinuous : ContinuousOn limitSecond region) :
    ContDiffOn ℝ 2 limit region ∧
      (∀ point ∈ region, HasFDerivWithinAt limit (limitFirst point) region point) ∧
      ∀ point ∈ region, HasFDerivWithinAt limitFirst (limitSecond point) region point := by
  have hlimitDerivative : ∀ point ∈ region,
      HasFDerivWithinAt limit (limitFirst point) region point := fun point hpoint =>
    hasFDerivWithinAt_of_uniform_derivative_limit hconvex hfirst
      hfunctionLimit hfirstLimit hfirstContinuous hpoint
  have hlimitSecondDerivative : ∀ point ∈ region,
      HasFDerivWithinAt limitFirst (limitSecond point) region point := fun point hpoint =>
    hasFDerivWithinAt_of_uniform_derivative_limit hconvex hsecond
      (fun point hpoint => hfirstLimit.tendsto_at hpoint) hsecondLimit hsecondContinuous hpoint
  have hfirstRegularity : ContDiffOn ℝ 1 limitFirst region := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hunique]
    exact ⟨by simp, limitSecond, contDiffOn_zero.mpr hsecondContinuous, hlimitSecondDerivative⟩
  refine ⟨?_, hlimitDerivative, hlimitSecondDerivative⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hunique]
  exact ⟨by simp, limitFirst, hfirstRegularity, hlimitDerivative⟩

end

end JSPPenrose
