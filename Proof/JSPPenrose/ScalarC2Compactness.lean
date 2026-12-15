module

public import JSPPenrose.ScalarJetCompactness
public import JSPPenrose.UniformDerivativeLimit

/-!
Equicontinuity and a uniform bound on the value, first derivative and
second derivative give a C2 convergent subsequence on a compact convex
region. The derivatives at its boundary are derivatives within the region.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Metric Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem scalarJetWithin_continuousOn {region : Set E} {function : E → ℝ}
    (hsmooth : ContDiffOn ℝ 2 function region) (hunique : UniqueDiffOn ℝ region) :
    ContinuousOn (scalarJetWithin region function) region := by
  have hfirst : ContDiffOn ℝ 1 (fderivWithin ℝ function region) region :=
    hsmooth.fderivWithin hunique (by norm_num)
  have hsecond : ContDiffOn ℝ 0 (fderivWithin ℝ (fderivWithin ℝ function region) region) region :=
    hfirst.fderivWithin hunique (by norm_num)
  exact hsmooth.continuousOn.prodMk (hfirst.continuousOn.prodMk hsecond.continuousOn)

def extendScalarJet (region : Set E) (jet : region → ScalarJet E) : E → ScalarJet E :=
  Function.extend Subtype.val jet (fun _ => 0)

omit [FiniteDimensional ℝ E] in
theorem extendScalarJet_apply (region : Set E) (jet : region → ScalarJet E) (point : region) :
    extendScalarJet region jet point = jet point :=
  Subtype.val_injective.extend_apply jet (fun _ => 0) point

omit [FiniteDimensional ℝ E] in
theorem extendScalarJet_continuousOn (region : Set E) {jet : region → ScalarJet E}
    (hcontinuous : Continuous jet) : ContinuousOn (extendScalarJet region jet) region := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hequal : region.domRestrict (extendScalarJet region jet) = jet := by
    funext point
    exact extendScalarJet_apply region jet point
  rwa [hequal]

omit [FiniteDimensional ℝ E] in
theorem scalarJetWithin_uniform_limit_components {region : Set E} {sequence : ℕ → E → ℝ}
    {jet : region → ScalarJet E} {subsequence : ℕ → ℕ}
    (hlimit : TendstoUniformly
      (fun index (point : region) => scalarJetWithin region (sequence (subsequence index)) point)
      jet atTop) :
    TendstoUniformlyOn (sequence ∘ subsequence)
        (fun point => (extendScalarJet region jet point).1) atTop region ∧
      TendstoUniformlyOn (fun index => fderivWithin ℝ (sequence (subsequence index)) region)
        (fun point => (extendScalarJet region jet point).2.1) atTop region ∧
      TendstoUniformlyOn (fun index =>
        fderivWithin ℝ (fderivWithin ℝ (sequence (subsequence index)) region) region)
        (fun point => (extendScalarJet region jet point).2.2) atTop region := by
  have hfirst := uniformContinuous_fst.comp_tendstoUniformly hlimit
  have hrest := uniformContinuous_snd.comp_tendstoUniformly hlimit
  have hsecond := uniformContinuous_fst.comp_tendstoUniformly hrest
  have hthird := uniformContinuous_snd.comp_tendstoUniformly hrest
  have hvalue : (fun point : region => (extendScalarJet region jet point).1) =
      fun point => (jet point).1 := by
    funext point
    rw [extendScalarJet_apply region jet point]
  have hfirstValue : (fun point : region => (extendScalarJet region jet point).2.1) =
      fun point => (jet point).2.1 := by
    funext point
    rw [extendScalarJet_apply region jet point]
  have hsecondValue : (fun point : region => (extendScalarJet region jet point).2.2) =
      fun point => (jet point).2.2 := by
    funext point
    rw [extendScalarJet_apply region jet point]
  constructor
  · rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    change TendstoUniformly _ (fun point : region => (extendScalarJet region jet point).1) atTop
    rw [hvalue]
    exact hfirst
  constructor
  · rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    change TendstoUniformly _ (fun point : region => (extendScalarJet region jet point).2.1) atTop
    rw [hfirstValue]
    exact hsecond
  · rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    change TendstoUniformly _ (fun point : region => (extendScalarJet region jet point).2.2) atTop
    rw [hsecondValue]
    exact hthird

omit [FiniteDimensional ℝ E] in
theorem scalarJetWithin_limit_is_C2
    (region : Set E) (hconvex : Convex ℝ region) (hunique : UniqueDiffOn ℝ region)
    (sequence : ℕ → E → ℝ) (hsmooth : ∀ index, ContDiffOn ℝ 2 (sequence index) region)
    (jet : region → ScalarJet E) (hjetContinuous : Continuous jet)
    (hjetLimit : TendstoUniformly
      (fun index (point : region) => scalarJetWithin region (sequence index) point) jet atTop) :
    let limit := fun point => (extendScalarJet region jet point).1
    ContDiffOn ℝ 2 limit region ∧
      TendstoUniformlyOn sequence limit atTop region ∧
      TendstoUniformlyOn (fun index => fderivWithin ℝ (sequence index) region)
        (fderivWithin ℝ limit region) atTop region ∧
      TendstoUniformlyOn (fun index =>
        fderivWithin ℝ (fderivWithin ℝ (sequence index) region) region)
        (fderivWithin ℝ (fderivWithin ℝ limit region) region) atTop region := by
  obtain ⟨hvalue, hfirst, hsecond⟩ :=
    scalarJetWithin_uniform_limit_components (subsequence := id) hjetLimit
  have hcontinuous := extendScalarJet_continuousOn region hjetContinuous
  have hfirstContinuous := hcontinuous.snd.fst
  have hsecondContinuous := hcontinuous.snd.snd
  have hfirstDerivative (index : ℕ) (point : E) (hpoint : point ∈ region) :
      HasFDerivWithinAt (sequence index)
        (fderivWithin ℝ (sequence index) region point) region point :=
    ((hsmooth index).differentiableOn (by norm_num) point hpoint).hasFDerivWithinAt
  have hsecondDerivative (index : ℕ) (point : E) (hpoint : point ∈ region) :
      HasFDerivWithinAt (fderivWithin ℝ (sequence index) region)
        (fderivWithin ℝ (fderivWithin ℝ (sequence index) region) region point) region point := by
    have hregularity : ContDiffOn ℝ 1 (fderivWithin ℝ (sequence index) region) region :=
      (hsmooth index).fderivWithin hunique (by norm_num)
    exact (hregularity.differentiableOn one_ne_zero point hpoint).hasFDerivWithinAt
  obtain ⟨hregular, hderivative, hderivativeSecond⟩ := contDiffOn_two_of_uniform_derivative_limits
    hconvex hunique hfirstDerivative hsecondDerivative
    (fun point hpoint => hvalue.tendsto_at hpoint) hfirst hsecond hfirstContinuous hsecondContinuous
  let limit : E → ℝ := fun point => (extendScalarJet region jet point).1
  have hidentification : EqOn (fderivWithin ℝ limit region)
      (fun point => (extendScalarJet region jet point).2.1) region :=
    fun point hpoint => (hderivative point hpoint).fderivWithin (hunique point hpoint)
  have hsecondIdentification : EqOn
      (fderivWithin ℝ (fderivWithin ℝ limit region) region)
      (fun point => (extendScalarJet region jet point).2.2) region := by
    intro point hpoint
    have h := hderivativeSecond point hpoint
    have hequal : fderivWithin ℝ limit region =ᶠ[𝓝[region] point]
        (fun point => (extendScalarJet region jet point).2.1) := by
      filter_upwards [self_mem_nhdsWithin] with other hother
      exact hidentification hother
    exact (h.congr_of_eventuallyEq hequal (hidentification hpoint)).fderivWithin
      (hunique point hpoint)
  exact ⟨hregular, hvalue,
    hfirst.congr_right hidentification.symm, hsecond.congr_right hsecondIdentification.symm⟩

theorem exists_C2_convergent_subsequence
    (region : Set E) (hcompact : IsCompact region) (hconvex : Convex ℝ region)
    (hunique : UniqueDiffOn ℝ region) (sequence : ℕ → E → ℝ)
    (hsmooth : ∀ index, ContDiffOn ℝ 2 (sequence index) region)
    (hequicontinuous : Equicontinuous
      (fun index (point : region) => scalarJetWithin region (sequence index) point))
    (bound : ℝ) (hbound : ∀ index point, point ∈ region →
      ‖scalarJetWithin region (sequence index) point‖ ≤ bound) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : E → ℝ,
      ContDiffOn ℝ 2 limit region ∧
      TendstoUniformlyOn (sequence ∘ subsequence) limit atTop region ∧
      TendstoUniformlyOn (fun index => fderivWithin ℝ (sequence (subsequence index)) region)
        (fderivWithin ℝ limit region) atTop region ∧
      TendstoUniformlyOn (fun index =>
        fderivWithin ℝ (fderivWithin ℝ (sequence (subsequence index)) region) region)
        (fderivWithin ℝ (fderivWithin ℝ limit region) region) atTop region := by
  obtain ⟨jet, hjetContinuous, subsequence, hsubsequence, hjetLimit⟩ :=
    exists_uniformly_convergent_scalarJetWithin region hcompact sequence
      (fun index => scalarJetWithin_continuousOn (hsmooth index) hunique)
      hequicontinuous bound hbound
  exact ⟨subsequence, hsubsequence, fun point => (extendScalarJet region jet point).1,
    scalarJetWithin_limit_is_C2 region hconvex hunique (sequence ∘ subsequence)
      (fun index => hsmooth (subsequence index)) jet hjetContinuous hjetLimit⟩

end

end JSPPenrose
