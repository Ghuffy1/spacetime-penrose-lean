module

public import JSPPenrose.ScalarC2Compactness
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
Bounds on a scalar two-jet and a common Hölder modulus for its second
derivative give equicontinuity of the entire jet on a convex region.
On a compact region these estimates produce a C2 convergent subsequence.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Metric Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scalarJetWithin_dist_le {region : Set E} (hconvex : Convex ℝ region)
    (hunique : UniqueDiffOn ℝ region) {function : E → ℝ}
    (hsmooth : ContDiffOn ℝ 2 function region) {bound holder exponent : ℝ}
    (hbound : ∀ point ∈ region, ‖scalarJetWithin region function point‖ ≤ bound)
    (hholder : ∀ first ∈ region, ∀ second ∈ region,
      dist (fderivWithin ℝ (fderivWithin ℝ function region) region first)
          (fderivWithin ℝ (fderivWithin ℝ function region) region second) ≤
        holder * dist first second ^ exponent)
    {first second : E} (hfirst : first ∈ region) (hsecond : second ∈ region) :
    dist (scalarJetWithin region function first) (scalarJetWithin region function second) ≤
      max (bound * dist first second) (holder * dist first second ^ exponent) := by
  have hfirstBound (point : E) (hpoint : point ∈ region) :
      ‖fderivWithin ℝ function region point‖ ≤ bound :=
    (norm_fst_le (scalarJetWithin region function point).2).trans
      ((norm_snd_le (scalarJetWithin region function point)).trans (hbound point hpoint))
  have hsecondBound (point : E) (hpoint : point ∈ region) :
      ‖fderivWithin ℝ (fderivWithin ℝ function region) region point‖ ≤ bound :=
    (norm_snd_le (scalarJetWithin region function point).2).trans
      ((norm_snd_le (scalarJetWithin region function point)).trans (hbound point hpoint))
  have hfirstSmooth : ContDiffOn ℝ 1 (fderivWithin ℝ function region) region :=
    hsmooth.fderivWithin hunique (by norm_num)
  have hvalue : dist (function first) (function second) ≤ bound * dist first second := by
    simpa only [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderivWithin_le
      (hsmooth.differentiableOn (by norm_num)) hfirstBound hconvex hsecond hfirst
  have hderivative : dist (fderivWithin ℝ function region first)
      (fderivWithin ℝ function region second) ≤ bound * dist first second := by
    simpa only [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderivWithin_le
      (hfirstSmooth.differentiableOn one_ne_zero) hsecondBound hconvex hsecond hfirst
  change max (dist (function first) (function second))
    (max (dist (fderivWithin ℝ function region first) (fderivWithin ℝ function region second))
      (dist (fderivWithin ℝ (fderivWithin ℝ function region) region first)
        (fderivWithin ℝ (fderivWithin ℝ function region) region second))) ≤ _
  exact max_le (hvalue.trans (le_max_left _ _))
    (max_le (hderivative.trans (le_max_left _ _))
      ((hholder first hfirst second hsecond).trans (le_max_right _ _)))

theorem scalarJetWithin_equicontinuous_of_holder
    {region : Set E} (hconvex : Convex ℝ region) (hunique : UniqueDiffOn ℝ region)
    (sequence : ℕ → E → ℝ) (hsmooth : ∀ index, ContDiffOn ℝ 2 (sequence index) region)
    (bound holder exponent : ℝ) (hexponent : 0 < exponent)
    (hbound : ∀ index point, point ∈ region → ‖scalarJetWithin region (sequence index) point‖ ≤ bound)
    (hholder : ∀ index first, first ∈ region → ∀ second, second ∈ region →
      dist (fderivWithin ℝ (fderivWithin ℝ (sequence index) region) region first)
          (fderivWithin ℝ (fderivWithin ℝ (sequence index) region) region second) ≤
        holder * dist first second ^ exponent) :
    Equicontinuous (fun index (point : region) => scalarJetWithin region (sequence index) point) := by
  let modulus : ℝ → ℝ := fun distance => max (bound * distance) (holder * distance ^ exponent)
  have hmodulus : Tendsto modulus (𝓝 0) (𝓝 0) := by
    have hcontinuous : Continuous modulus :=
      (continuous_const.mul continuous_id).max
        (continuous_const.mul (Real.continuous_rpow_const hexponent.le))
    have hzero : modulus 0 = 0 := by simp [modulus, Real.zero_rpow hexponent.ne']
    simpa only [hzero] using hcontinuous.continuousAt.tendsto (x := (0 : ℝ))
  exact equicontinuous_of_common_modulus
    (fun index (point : region) => scalarJetWithin region (sequence index) point) modulus hmodulus
    (fun first second index => scalarJetWithin_dist_le hconvex hunique (hsmooth index)
      (hbound index) (hholder index) first.property second.property)

theorem exists_C2_convergent_subsequence_of_holder [FiniteDimensional ℝ E]
    (region : Set E) (hcompact : IsCompact region) (hconvex : Convex ℝ region)
    (hunique : UniqueDiffOn ℝ region) (sequence : ℕ → E → ℝ)
    (hsmooth : ∀ index, ContDiffOn ℝ 2 (sequence index) region)
    (bound holder exponent : ℝ) (hexponent : 0 < exponent)
    (hbound : ∀ index point, point ∈ region → ‖scalarJetWithin region (sequence index) point‖ ≤ bound)
    (hholder : ∀ index first, first ∈ region → ∀ second, second ∈ region →
      dist (fderivWithin ℝ (fderivWithin ℝ (sequence index) region) region first)
          (fderivWithin ℝ (fderivWithin ℝ (sequence index) region) region second) ≤
        holder * dist first second ^ exponent) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : E → ℝ,
      ContDiffOn ℝ 2 limit region ∧
      TendstoUniformlyOn (sequence ∘ subsequence) limit atTop region ∧
      TendstoUniformlyOn (fun index => fderivWithin ℝ (sequence (subsequence index)) region)
        (fderivWithin ℝ limit region) atTop region ∧
      TendstoUniformlyOn (fun index =>
        fderivWithin ℝ (fderivWithin ℝ (sequence (subsequence index)) region) region)
        (fderivWithin ℝ (fderivWithin ℝ limit region) region) atTop region :=
  exists_C2_convergent_subsequence region hcompact hconvex hunique sequence hsmooth
    (scalarJetWithin_equicontinuous_of_holder hconvex hunique sequence hsmooth
      bound holder exponent hexponent hbound hholder) bound hbound

end

end JSPPenrose
