module

public import JSPPenrose.ScalarJetCompactness
public import JSPPenrose.UniformDerivativeLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
Uniformly bounded scalar values and first derivatives with a common
Hölder modulus for the first derivatives have a C1 convergent subsequence
on a compact convex set. Derivatives are taken within that set.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Metric Set
open scoped Topology ContDiff

abbrev ScalarFirstJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℝ × (E →L[ℝ] ℝ)

def scalarFirstJetWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (region : Set E) (function : E → ℝ) (point : E) : ScalarFirstJet E :=
  (function point, fderivWithin ℝ function region point)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scalarFirstJetWithin_continuousOn {region : Set E} {function : E → ℝ}
    (hsmooth : ContDiffOn ℝ 1 function region) (hunique : UniqueDiffOn ℝ region) :
    ContinuousOn (scalarFirstJetWithin region function) region := by
  have hfirst : ContDiffOn ℝ 0 (fderivWithin ℝ function region) region :=
    hsmooth.fderivWithin hunique (by norm_num)
  exact hsmooth.continuousOn.prodMk hfirst.continuousOn

theorem scalarFirstJetWithin_norm_le (region : Set E) (function : E → ℝ) (point : E)
    {bound : ℝ} (hvalue : |function point| ≤ bound)
    (hfirst : ‖fderivWithin ℝ function region point‖ ≤ bound) :
    ‖scalarFirstJetWithin region function point‖ ≤ bound := by
  change max ‖function point‖ ‖fderivWithin ℝ function region point‖ ≤ bound
  exact max_le (by simpa only [Real.norm_eq_abs] using hvalue) hfirst

theorem scalarFirstJetWithin_dist_le {region : Set E} (hconvex : Convex ℝ region)
    {function : E → ℝ} (hsmooth : ContDiffOn ℝ 1 function region)
    {bound holder exponent : ℝ}
    (hbound : ∀ point ∈ region, ‖scalarFirstJetWithin region function point‖ ≤ bound)
    (hholder : ∀ first ∈ region, ∀ second ∈ region,
      dist (fderivWithin ℝ function region first) (fderivWithin ℝ function region second) ≤
        holder * dist first second ^ exponent)
    {first second : E} (hfirst : first ∈ region) (hsecond : second ∈ region) :
    dist (scalarFirstJetWithin region function first) (scalarFirstJetWithin region function second) ≤
      max (bound * dist first second) (holder * dist first second ^ exponent) := by
  have hfirstBound (point : E) (hpoint : point ∈ region) :
      ‖fderivWithin ℝ function region point‖ ≤ bound :=
    (norm_snd_le (scalarFirstJetWithin region function point)).trans (hbound point hpoint)
  have hvalue : dist (function first) (function second) ≤ bound * dist first second := by
    simpa only [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderivWithin_le
      (hsmooth.differentiableOn one_ne_zero) hfirstBound hconvex hsecond hfirst
  change max (dist (function first) (function second))
    (dist (fderivWithin ℝ function region first) (fderivWithin ℝ function region second)) ≤ _
  exact max_le (hvalue.trans (le_max_left _ _))
    ((hholder first hfirst second hsecond).trans (le_max_right _ _))

theorem scalarFirstJetWithin_equicontinuous_of_holder
    {region : Set E} (hconvex : Convex ℝ region)
    (sequence : ℕ → E → ℝ) (hsmooth : ∀ index, ContDiffOn ℝ 1 (sequence index) region)
    (bound holder exponent : ℝ) (hexponent : 0 < exponent)
    (hbound : ∀ index point, point ∈ region → ‖scalarFirstJetWithin region (sequence index) point‖ ≤ bound)
    (hholder : ∀ index first, first ∈ region → ∀ second, second ∈ region →
      dist (fderivWithin ℝ (sequence index) region first)
          (fderivWithin ℝ (sequence index) region second) ≤
        holder * dist first second ^ exponent) :
    Equicontinuous (fun index (point : region) => scalarFirstJetWithin region (sequence index) point) := by
  let modulus : ℝ → ℝ := fun distance => max (bound * distance) (holder * distance ^ exponent)
  have hmodulus : Tendsto modulus (𝓝 0) (𝓝 0) := by
    have hcontinuous : Continuous modulus :=
      (continuous_const.mul continuous_id).max
        (continuous_const.mul (Real.continuous_rpow_const hexponent.le))
    have hzero : modulus 0 = 0 := by simp [modulus, Real.zero_rpow hexponent.ne']
    simpa only [hzero] using hcontinuous.continuousAt.tendsto (x := (0 : ℝ))
  exact equicontinuous_of_common_modulus
    (fun index (point : region) => scalarFirstJetWithin region (sequence index) point) modulus hmodulus
    (fun first second index => scalarFirstJetWithin_dist_le hconvex (hsmooth index)
      (hbound index) (hholder index) first.property second.property)

def extendScalarFirstJet (region : Set E) (jet : region → ScalarFirstJet E) : E → ScalarFirstJet E :=
  Function.extend Subtype.val jet (fun _ => 0)

theorem extendScalarFirstJet_apply (region : Set E) (jet : region → ScalarFirstJet E) (point : region) :
    extendScalarFirstJet region jet point = jet point :=
  Subtype.val_injective.extend_apply jet (fun _ => 0) point

theorem extendScalarFirstJet_continuousOn (region : Set E) {jet : region → ScalarFirstJet E}
    (hcontinuous : Continuous jet) : ContinuousOn (extendScalarFirstJet region jet) region := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hequal : region.domRestrict (extendScalarFirstJet region jet) = jet := by
    funext point
    exact extendScalarFirstJet_apply region jet point
  rwa [hequal]

theorem scalarFirstJetWithin_uniform_limit_components
    {region : Set E} {sequence : ℕ → E → ℝ} {jet : region → ScalarFirstJet E}
    (hlimit : TendstoUniformly
      (fun index (point : region) => scalarFirstJetWithin region (sequence index) point) jet atTop) :
    TendstoUniformlyOn sequence (fun point => (extendScalarFirstJet region jet point).1) atTop region ∧
      TendstoUniformlyOn (fun index => fderivWithin ℝ (sequence index) region)
        (fun point => (extendScalarFirstJet region jet point).2) atTop region := by
  have hvalue := uniformContinuous_fst.comp_tendstoUniformly hlimit
  have hfirst := uniformContinuous_snd.comp_tendstoUniformly hlimit
  have hvalueEq : (fun point : region => (extendScalarFirstJet region jet point).1) =
      fun point => (jet point).1 := by
    funext point
    rw [extendScalarFirstJet_apply region jet point]
  have hfirstEq : (fun point : region => (extendScalarFirstJet region jet point).2) =
      fun point => (jet point).2 := by
    funext point
    rw [extendScalarFirstJet_apply region jet point]
  constructor
  · rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    change TendstoUniformly _ (fun point : region => (extendScalarFirstJet region jet point).1) atTop
    rw [hvalueEq]
    exact hvalue
  · rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    change TendstoUniformly _ (fun point : region => (extendScalarFirstJet region jet point).2) atTop
    rw [hfirstEq]
    exact hfirst

theorem scalarFirstJetWithin_limit_is_C1
    (region : Set E) (hconvex : Convex ℝ region) (hunique : UniqueDiffOn ℝ region)
    (sequence : ℕ → E → ℝ) (hsmooth : ∀ index, ContDiffOn ℝ 1 (sequence index) region)
    (jet : region → ScalarFirstJet E) (hjetContinuous : Continuous jet)
    (hjetLimit : TendstoUniformly
      (fun index (point : region) => scalarFirstJetWithin region (sequence index) point) jet atTop) :
    let limit := fun point => (extendScalarFirstJet region jet point).1
    ContDiffOn ℝ 1 limit region ∧
      TendstoUniformlyOn sequence limit atTop region ∧
      TendstoUniformlyOn (fun index => fderivWithin ℝ (sequence index) region)
        (fderivWithin ℝ limit region) atTop region := by
  obtain ⟨hvalue, hfirst⟩ := scalarFirstJetWithin_uniform_limit_components hjetLimit
  have hfirstContinuous := (extendScalarFirstJet_continuousOn region hjetContinuous).snd
  have hsequenceDerivative (index : ℕ) (point : E) (hpoint : point ∈ region) :
      HasFDerivWithinAt (sequence index)
        (fderivWithin ℝ (sequence index) region point) region point :=
    ((hsmooth index).differentiableOn one_ne_zero point hpoint).hasFDerivWithinAt
  have hderivative : ∀ point ∈ region,
      HasFDerivWithinAt (fun other => (extendScalarFirstJet region jet other).1)
        (extendScalarFirstJet region jet point).2 region point := fun point hpoint =>
    hasFDerivWithinAt_of_uniform_derivative_limit hconvex hsequenceDerivative
      (fun point hpoint => hvalue.tendsto_at hpoint) hfirst hfirstContinuous hpoint
  let limit : E → ℝ := fun point => (extendScalarFirstJet region jet point).1
  have hregular : ContDiffOn ℝ 1 limit region := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hunique]
    exact ⟨by simp, fun point => (extendScalarFirstJet region jet point).2,
      contDiffOn_zero.mpr hfirstContinuous, hderivative⟩
  have hidentification : EqOn (fderivWithin ℝ limit region)
      (fun point => (extendScalarFirstJet region jet point).2) region :=
    fun point hpoint => (hderivative point hpoint).fderivWithin (hunique point hpoint)
  exact ⟨hregular, hvalue, hfirst.congr_right hidentification.symm⟩

theorem exists_C1_convergent_subsequence [FiniteDimensional ℝ E]
    (region : Set E) (hcompact : IsCompact region) (hconvex : Convex ℝ region)
    (hunique : UniqueDiffOn ℝ region) (sequence : ℕ → E → ℝ)
    (hsmooth : ∀ index, ContDiffOn ℝ 1 (sequence index) region)
    (hequicontinuous : Equicontinuous
      (fun index (point : region) => scalarFirstJetWithin region (sequence index) point))
    (bound : ℝ) (hbound : ∀ index point, point ∈ region →
      ‖scalarFirstJetWithin region (sequence index) point‖ ≤ bound) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : E → ℝ,
      ContDiffOn ℝ 1 limit region ∧
      TendstoUniformlyOn (sequence ∘ subsequence) limit atTop region ∧
      TendstoUniformlyOn (fun index => fderivWithin ℝ (sequence (subsequence index)) region)
        (fderivWithin ℝ limit region) atTop region := by
  let : CompactSpace region := isCompact_iff_compactSpace.mp hcompact
  obtain ⟨jet, hjetContinuous, subsequence, hsubsequence, hjetLimit⟩ :=
    exists_uniformly_convergent_subsequence
      (fun index (point : region) => scalarFirstJetWithin region (sequence index) point)
      (fun index => (scalarFirstJetWithin_continuousOn (hsmooth index) hunique).domRestrict)
      hequicontinuous bound (fun index point => hbound index point point.property)
  exact ⟨subsequence, hsubsequence, fun point => (extendScalarFirstJet region jet point).1,
    scalarFirstJetWithin_limit_is_C1 region hconvex hunique (sequence ∘ subsequence)
      (fun index => hsmooth (subsequence index)) jet hjetContinuous hjetLimit⟩

theorem exists_C1_convergent_subsequence_of_holder [FiniteDimensional ℝ E]
    (region : Set E) (hcompact : IsCompact region) (hconvex : Convex ℝ region)
    (hunique : UniqueDiffOn ℝ region) (sequence : ℕ → E → ℝ)
    (hsmooth : ∀ index, ContDiffOn ℝ 1 (sequence index) region)
    (bound holder exponent : ℝ) (hexponent : 0 < exponent)
    (hbound : ∀ index point, point ∈ region → ‖scalarFirstJetWithin region (sequence index) point‖ ≤ bound)
    (hholder : ∀ index first, first ∈ region → ∀ second, second ∈ region →
      dist (fderivWithin ℝ (sequence index) region first)
          (fderivWithin ℝ (sequence index) region second) ≤
        holder * dist first second ^ exponent) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : E → ℝ,
      ContDiffOn ℝ 1 limit region ∧
      TendstoUniformlyOn (sequence ∘ subsequence) limit atTop region ∧
      TendstoUniformlyOn (fun index => fderivWithin ℝ (sequence (subsequence index)) region)
        (fderivWithin ℝ limit region) atTop region :=
  exists_C1_convergent_subsequence region hcompact hconvex hunique sequence hsmooth
    (scalarFirstJetWithin_equicontinuous_of_holder hconvex sequence hsmooth
      bound holder exponent hexponent hbound hholder) bound hbound

theorem exists_C1_convergent_subsequence_of_eventual_holder [FiniteDimensional ℝ E]
    (region : Set E) (hcompact : IsCompact region) (hconvex : Convex ℝ region)
    (hunique : UniqueDiffOn ℝ region) (sequence : ℕ → E → ℝ)
    (bound holder exponent : ℝ) (hexponent : 0 < exponent)
    (heventual : ∀ᶠ index in atTop,
      ContDiffOn ℝ 1 (sequence index) region ∧
      (∀ point ∈ region, ‖scalarFirstJetWithin region (sequence index) point‖ ≤ bound) ∧
      ∀ first ∈ region, ∀ second ∈ region,
        dist (fderivWithin ℝ (sequence index) region first)
            (fderivWithin ℝ (sequence index) region second) ≤
          holder * dist first second ^ exponent) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : E → ℝ,
      ContDiffOn ℝ 1 limit region ∧
      TendstoUniformlyOn (sequence ∘ subsequence) limit atTop region ∧
      TendstoUniformlyOn (fun index => fderivWithin ℝ (sequence (subsequence index)) region)
        (fderivWithin ℝ limit region) atTop region := by
  obtain ⟨threshold, hthreshold⟩ := eventually_atTop.mp heventual
  have htail (index : ℕ) := hthreshold (index + threshold) (Nat.le_add_left threshold index)
  obtain ⟨subsequence, hsubsequence, limit, hregular, hvalue, hfirst⟩ :=
    exists_C1_convergent_subsequence_of_holder region hcompact hconvex hunique
      (fun index => sequence (index + threshold)) (fun index => (htail index).1)
      bound holder exponent hexponent
      (fun index => (htail index).2.1) (fun index => (htail index).2.2)
  refine ⟨fun index => subsequence index + threshold,
    fun _ _ hlt => Nat.add_lt_add_right (hsubsequence hlt) threshold, limit, hregular, ?_, ?_⟩
  · exact hvalue
  · exact hfirst

end

end JSPPenrose
