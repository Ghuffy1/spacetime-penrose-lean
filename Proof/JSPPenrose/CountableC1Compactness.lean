module

public import JSPPenrose.ScalarC1Compactness
public import JSPPenrose.CountableScalarCompactness

/-!
A single subsequence gives C1 limits in a countable family of compact
convex coordinate regions. Each region may have its own threshold after
which the scalar and its first derivative satisfy the required bounds.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Set
open scoped Topology ContDiff

theorem exists_C1_convergent_coordinate_subsequence
    {I E : Type*} [Countable I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (region : I → Set E) (hcompact : ∀ patch, IsCompact (region patch))
    (hconvex : ∀ patch, Convex ℝ (region patch))
    (hunique : ∀ patch, UniqueDiffOn ℝ (region patch))
    (sequence : ℕ → I → E → ℝ)
    (hsmooth : ∀ index patch, ContDiffOn ℝ 1 (sequence index patch) (region patch))
    (hequicontinuous : ∀ patch, Equicontinuous
      (fun index (point : region patch) => scalarFirstJetWithin (region patch) (sequence index patch) point))
    (bound : I → ℝ) (hbound : ∀ index patch point, point ∈ region patch →
      ‖scalarFirstJetWithin (region patch) (sequence index patch) point‖ ≤ bound patch) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : I → E → ℝ,
      ∀ patch, ContDiffOn ℝ 1 (limit patch) (region patch) ∧
        TendstoUniformlyOn (fun index => sequence (subsequence index) patch) (limit patch)
          atTop (region patch) ∧
        TendstoUniformlyOn
          (fun index => fderivWithin ℝ (sequence (subsequence index) patch) (region patch))
          (fderivWithin ℝ (limit patch) (region patch)) atTop (region patch) := by
  let : ∀ patch, CompactSpace (region patch) :=
    fun patch => isCompact_iff_compactSpace.mp (hcompact patch)
  obtain ⟨jet, hjetContinuous, subsequence, hsubsequence, hjetLimit⟩ :=
    @exists_common_uniformly_convergent_subsequence I inferInstance
      (fun patch => region patch) (fun _ => ScalarFirstJet E)
      (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => inferInstance) (fun _ => inferInstance)
      (fun index patch (point : region patch) => scalarFirstJetWithin (region patch) (sequence index patch) point)
      (fun index patch => (scalarFirstJetWithin_continuousOn (hsmooth index patch) (hunique patch)).domRestrict)
      hequicontinuous bound (fun index patch point => hbound index patch point point.property)
  refine ⟨subsequence, hsubsequence,
    fun patch point => (extendScalarFirstJet (region patch) (jet patch) point).1, ?_⟩
  intro patch
  exact scalarFirstJetWithin_limit_is_C1 (region patch) (hconvex patch) (hunique patch)
    (fun index => sequence (subsequence index) patch)
    (fun index => hsmooth (subsequence index) patch) (jet patch) (hjetContinuous patch) (hjetLimit patch)

theorem exists_C1_convergent_coordinate_subsequence_of_eventual_holder
    {I E : Type*} [Countable I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (region : I → Set E) (hcompact : ∀ patch, IsCompact (region patch))
    (hconvex : ∀ patch, Convex ℝ (region patch))
    (hunique : ∀ patch, UniqueDiffOn ℝ (region patch))
    (sequence : ℕ → I → E → ℝ)
    (bound holder exponent : I → ℝ) (hexponent : ∀ patch, 0 < exponent patch)
    (heventual : ∀ patch, ∀ᶠ index in atTop,
      ContDiffOn ℝ 1 (sequence index patch) (region patch) ∧
      (∀ point ∈ region patch,
        ‖scalarFirstJetWithin (region patch) (sequence index patch) point‖ ≤ bound patch) ∧
      ∀ first ∈ region patch, ∀ second ∈ region patch,
        dist (fderivWithin ℝ (sequence index patch) (region patch) first)
          (fderivWithin ℝ (sequence index patch) (region patch) second) ≤
          holder patch * dist first second ^ exponent patch) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : I → E → ℝ,
      ∀ patch, ContDiffOn ℝ 1 (limit patch) (region patch) ∧
        TendstoUniformlyOn (fun index => sequence (subsequence index) patch) (limit patch)
          atTop (region patch) ∧
        TendstoUniformlyOn
          (fun index => fderivWithin ℝ (sequence (subsequence index) patch) (region patch))
          (fderivWithin ℝ (limit patch) (region patch)) atTop (region patch) := by
  classical
  choose threshold hthreshold using fun patch => eventually_atTop.mp (heventual patch)
  let cutoff (index : ℕ) (patch : I) : E → ℝ :=
    if threshold patch ≤ index then sequence index patch else fun _ => 0
  have hcutoffSmooth (index : ℕ) (patch : I) :
      ContDiffOn ℝ 1 (cutoff index patch) (region patch) := by
    by_cases hindex : threshold patch ≤ index
    · simpa only [cutoff, ite_eq_left hindex] using (hthreshold patch index hindex).1
    · simpa only [cutoff, ite_eq_right hindex] using
        (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : E => (0 : ℝ)) (region patch))
  have hcutoffBound (index : ℕ) (patch : I) (point : E) (hpoint : point ∈ region patch) :
      ‖scalarFirstJetWithin (region patch) (cutoff index patch) point‖ ≤ max (bound patch) 0 := by
    by_cases hindex : threshold patch ≤ index
    · simpa only [cutoff, ite_eq_left hindex] using
        ((hthreshold patch index hindex).2.1 point hpoint).trans (le_max_left (bound patch) 0)
    · have hzero : scalarFirstJetWithin (region patch) (fun _ : E => (0 : ℝ)) point = 0 := by
        have hfirst : fderivWithin ℝ (fun _ : E => (0 : ℝ)) (region patch) = 0 :=
          fderivWithin_fun_const 0
        simp only [scalarFirstJetWithin, hfirst, Pi.zero_apply, Prod.zero_eq_mk]
      rw [show cutoff index patch = (fun _ : E => (0 : ℝ)) from ite_eq_right hindex, hzero]
      simpa only [norm_zero] using (le_max_right (bound patch) (0 : ℝ))
  have hcutoffHolder (index : ℕ) (patch : I) (first : E) (hfirst : first ∈ region patch)
      (second : E) (hsecond : second ∈ region patch) :
      dist (fderivWithin ℝ (cutoff index patch) (region patch) first)
        (fderivWithin ℝ (cutoff index patch) (region patch) second) ≤
        max (holder patch) 0 * dist first second ^ exponent patch := by
    by_cases hindex : threshold patch ≤ index
    · have h := (hthreshold patch index hindex).2.2 first hfirst second hsecond
      simpa only [cutoff, ite_eq_left hindex] using h.trans
        (mul_le_mul_of_nonneg_right (le_max_left (holder patch) 0)
          (Real.rpow_nonneg dist_nonneg (exponent patch)))
    · simpa [cutoff, hindex] using mul_nonneg (le_max_right (holder patch) (0 : ℝ))
        (Real.rpow_nonneg (dist_nonneg : 0 ≤ dist first second) (exponent patch))
  obtain ⟨subsequence, hsubsequence, limit, hlimit⟩ :=
    exists_C1_convergent_coordinate_subsequence region hcompact hconvex hunique cutoff
      hcutoffSmooth
      (fun patch => scalarFirstJetWithin_equicontinuous_of_holder (hconvex patch)
        (fun index => cutoff index patch) (fun index => hcutoffSmooth index patch)
        (max (bound patch) 0) (max (holder patch) 0) (exponent patch) (hexponent patch)
        (fun index => hcutoffBound index patch) (fun index => hcutoffHolder index patch))
      (fun patch => max (bound patch) 0) hcutoffBound
  have hagree (patch : I) : ∀ᶠ index in atTop,
      cutoff (subsequence index) patch = sequence (subsequence index) patch := by
    filter_upwards [hsubsequence.tendsto_atTop.eventually (eventually_ge_atTop (threshold patch))]
      with index hindex
    simp only [cutoff, ite_eq_left hindex]
  refine ⟨subsequence, hsubsequence, limit, ?_⟩
  intro patch
  refine ⟨(hlimit patch).1, (hlimit patch).2.1.congr ?_, (hlimit patch).2.2.congr ?_⟩
  · filter_upwards [hagree patch] with index hindex
    exact fun _ _ => congrFun hindex _
  · filter_upwards [hagree patch] with index hindex
    rw [hindex]
    exact fun _ _ => rfl

end

end JSPPenrose
