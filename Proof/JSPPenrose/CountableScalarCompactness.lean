module

public import JSPPenrose.ScalarC2Compactness

/-!
A single subsequence converges uniformly in every member of a countable
family of compact domains. This supplies the extraction needed for an
exhaustion and for countably many coordinate patches.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Metric Set
open scoped Topology BoundedContinuousFunction

theorem exists_common_uniformly_convergent_subsequence
    {I : Type*} [Countable I] {X V : I → Type*}
    [∀ patch, TopologicalSpace (X patch)] [∀ patch, CompactSpace (X patch)]
    [∀ patch, NormedAddCommGroup (V patch)] [∀ patch, NormedSpace ℝ (V patch)]
    [∀ patch, FiniteDimensional ℝ (V patch)]
    (sequence : ℕ → ∀ patch, X patch → V patch)
    (hcontinuous : ∀ index patch, Continuous (sequence index patch))
    (hequicontinuous : ∀ patch, Equicontinuous (fun index => sequence index patch))
    (bound : I → ℝ) (hbound : ∀ index patch point, ‖sequence index patch point‖ ≤ bound patch) :
    ∃ limit : ∀ patch, X patch → V patch, (∀ patch, Continuous (limit patch)) ∧
      ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧
        ∀ patch, TendstoUniformly (fun index => sequence (subsequence index) patch)
          (limit patch) atTop := by
  let bundled (index : ℕ) (patch : I) : X patch →ᵇ V patch :=
    BoundedContinuousFunction.mkOfCompact ⟨sequence index patch, hcontinuous index patch⟩
  have hcompact (patch : I) : IsCompact (closure (range (fun index => bundled index patch))) := by
    have hequi : Equicontinuous
        ((↑) : range (fun index => bundled index patch) → X patch → V patch) := by
      intro point
      apply Metric.equicontinuousAt_iff_right.mpr
      intro epsilon hpositive
      have h := Metric.equicontinuousAt_iff_right.mp (hequicontinuous patch point) epsilon hpositive
      filter_upwards [h] with other hother
      rintro ⟨function, index, rfl⟩
      exact hother index
    exact BoundedContinuousFunction.arzela_ascoli
      (closedBall (0 : V patch) (bound patch)) (isCompact_closedBall _ _)
      (range (fun index => bundled index patch)) (by
        rintro function point ⟨index, rfl⟩
        change dist (sequence index patch point) 0 ≤ bound patch
        simpa only [dist_zero_right] using hbound index patch point) hequi
  have hproduct : IsCompact
      {functions : ∀ patch, X patch →ᵇ V patch |
        ∀ patch, functions patch ∈ closure (range (fun index => bundled index patch))} :=
    isCompact_pi_infinite hcompact
  obtain ⟨limit, _, subsequence, hsubsequence, hlimit⟩ :=
    hproduct.tendsto_subseq (fun index patch => subset_closure (mem_range_self index))
  refine ⟨fun patch => limit patch, fun patch => (limit patch).continuous,
    subsequence, hsubsequence, ?_⟩
  intro patch
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    (tendsto_pi_nhds.mp hlimit patch)

theorem exists_common_uniformly_convergent_scalarJetWithin
    {I E : Type*} [Countable I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (region : I → Set E) (hcompact : ∀ patch, IsCompact (region patch))
    (sequence : ℕ → E → ℝ)
    (hcontinuous : ∀ index patch, ContinuousOn (scalarJetWithin (region patch) (sequence index))
      (region patch))
    (hequicontinuous : ∀ patch, Equicontinuous
      (fun index (point : region patch) => scalarJetWithin (region patch) (sequence index) point))
    (bound : I → ℝ) (hbound : ∀ index patch point, point ∈ region patch →
      ‖scalarJetWithin (region patch) (sequence index) point‖ ≤ bound patch) :
    ∃ limit : ∀ patch, region patch → ScalarJet E, (∀ patch, Continuous (limit patch)) ∧
      ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧
        ∀ patch, TendstoUniformly
          (fun index (point : region patch) =>
            scalarJetWithin (region patch) (sequence (subsequence index)) point)
          (limit patch) atTop := by
  let : ∀ patch, CompactSpace (region patch) :=
    fun patch => isCompact_iff_compactSpace.mp (hcompact patch)
  exact exists_common_uniformly_convergent_subsequence
    (fun index patch (point : region patch) => scalarJetWithin (region patch) (sequence index) point)
    (fun index patch => (hcontinuous index patch).domRestrict) hequicontinuous bound
    (fun index patch point => hbound index patch point point.property)

theorem exists_C2_convergent_subsequence_on_countable_regions
    {I E : Type*} [Countable I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (region : I → Set E) (hcompact : ∀ patch, IsCompact (region patch))
    (hconvex : ∀ patch, Convex ℝ (region patch))
    (hunique : ∀ patch, UniqueDiffOn ℝ (region patch))
    (sequence : ℕ → E → ℝ)
    (hsmooth : ∀ index patch, ContDiffOn ℝ 2 (sequence index) (region patch))
    (hequicontinuous : ∀ patch, Equicontinuous
      (fun index (point : region patch) => scalarJetWithin (region patch) (sequence index) point))
    (bound : I → ℝ) (hbound : ∀ index patch point, point ∈ region patch →
      ‖scalarJetWithin (region patch) (sequence index) point‖ ≤ bound patch) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : E → ℝ,
      ∀ patch, ContDiffOn ℝ 2 limit (region patch) ∧
        TendstoUniformlyOn (sequence ∘ subsequence) limit atTop (region patch) ∧
        TendstoUniformlyOn
          (fun index => fderivWithin ℝ (sequence (subsequence index)) (region patch))
          (fderivWithin ℝ limit (region patch)) atTop (region patch) ∧
        TendstoUniformlyOn
          (fun index => fderivWithin ℝ
            (fderivWithin ℝ (sequence (subsequence index)) (region patch)) (region patch))
          (fderivWithin ℝ (fderivWithin ℝ limit (region patch)) (region patch)) atTop (region patch) := by
  obtain ⟨jet, hjetContinuous, subsequence, hsubsequence, hjetLimit⟩ :=
    exists_common_uniformly_convergent_scalarJetWithin region hcompact sequence
      (fun index patch => scalarJetWithin_continuousOn (hsmooth index patch) (hunique patch))
      hequicontinuous bound hbound
  let limit : E → ℝ := fun point => limUnder atTop (fun index => sequence (subsequence index) point)
  refine ⟨subsequence, hsubsequence, limit, ?_⟩
  intro patch
  obtain ⟨hregular, hvalue, hfirst, hsecond⟩ := scalarJetWithin_limit_is_C2
    (region patch) (hconvex patch) (hunique patch) (sequence ∘ subsequence)
    (fun index => hsmooth (subsequence index) patch) (jet patch) (hjetContinuous patch) (hjetLimit patch)
  have hequal : EqOn limit (fun point => (extendScalarJet (region patch) (jet patch) point).1)
      (region patch) := by
    intro point hpoint
    exact (hvalue.tendsto_at hpoint).limUnder_eq
  have hfirstEqual : EqOn (fderivWithin ℝ limit (region patch))
      (fderivWithin ℝ (fun point => (extendScalarJet (region patch) (jet patch) point).1)
        (region patch)) (region patch) := fun point hpoint => fderivWithin_congr' hequal hpoint
  have hsecondEqual : EqOn (fderivWithin ℝ (fderivWithin ℝ limit (region patch)) (region patch))
      (fderivWithin ℝ (fderivWithin ℝ
        (fun point => (extendScalarJet (region patch) (jet patch) point).1) (region patch))
        (region patch)) (region patch) := fun point hpoint => fderivWithin_congr' hfirstEqual hpoint
  exact ⟨hregular.congr (fun point hpoint => hequal hpoint), hvalue.congr_right hequal.symm,
    hfirst.congr_right hfirstEqual.symm, hsecond.congr_right hsecondEqual.symm⟩

theorem exists_C2_convergent_coordinate_subsequence
    {I E : Type*} [Countable I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (region : I → Set E) (hcompact : ∀ patch, IsCompact (region patch))
    (hconvex : ∀ patch, Convex ℝ (region patch))
    (hunique : ∀ patch, UniqueDiffOn ℝ (region patch))
    (sequence : ℕ → I → E → ℝ)
    (hsmooth : ∀ index patch, ContDiffOn ℝ 2 (sequence index patch) (region patch))
    (hequicontinuous : ∀ patch, Equicontinuous
      (fun index (point : region patch) => scalarJetWithin (region patch) (sequence index patch) point))
    (bound : I → ℝ) (hbound : ∀ index patch point, point ∈ region patch →
      ‖scalarJetWithin (region patch) (sequence index patch) point‖ ≤ bound patch) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : I → E → ℝ,
      ∀ patch, ContDiffOn ℝ 2 (limit patch) (region patch) ∧
        TendstoUniformlyOn (fun index => sequence (subsequence index) patch) (limit patch)
          atTop (region patch) ∧
        TendstoUniformlyOn
          (fun index => fderivWithin ℝ (sequence (subsequence index) patch) (region patch))
          (fderivWithin ℝ (limit patch) (region patch)) atTop (region patch) ∧
        TendstoUniformlyOn
          (fun index => fderivWithin ℝ
            (fderivWithin ℝ (sequence (subsequence index) patch) (region patch)) (region patch))
          (fderivWithin ℝ (fderivWithin ℝ (limit patch) (region patch)) (region patch))
          atTop (region patch) := by
  let : ∀ patch, CompactSpace (region patch) :=
    fun patch => isCompact_iff_compactSpace.mp (hcompact patch)
  obtain ⟨jet, hjetContinuous, subsequence, hsubsequence, hjetLimit⟩ :=
    @exists_common_uniformly_convergent_subsequence I inferInstance
      (fun patch => region patch) (fun _ => ScalarJet E)
      (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => inferInstance) (fun _ => inferInstance)
      (fun index patch (point : region patch) => scalarJetWithin (region patch) (sequence index patch) point)
      (fun index patch => (scalarJetWithin_continuousOn (hsmooth index patch) (hunique patch)).domRestrict)
      hequicontinuous bound (fun index patch point => hbound index patch point point.property)
  refine ⟨subsequence, hsubsequence,
    fun patch point => (extendScalarJet (region patch) (jet patch) point).1, ?_⟩
  intro patch
  exact scalarJetWithin_limit_is_C2 (region patch) (hconvex patch) (hunique patch)
    (fun index => sequence (subsequence index) patch)
    (fun index => hsmooth (subsequence index) patch) (jet patch) (hjetContinuous patch) (hjetLimit patch)

end

end JSPPenrose
