module

public import JSPPenrose.CompactC1Jet
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Uniformly bounded compatible first jets with one common modulus are precompact. -/

@[expose] public section

namespace JSPPenrose.CompactC1Jet

noncomputable section

open Filter Metric Set Topology
open scoped Topology BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} [CompactSpace K]

theorem isCompact_closure_of_common_modulus
    (family : Set (Ambient K)) (bound : ℝ) (hbound : 0 ≤ bound)
    (modulus : ℝ → ℝ) (hmodulus : Tendsto modulus (𝓝 0) (𝓝 0))
    (hbounded : ∀ jet ∈ family, ∀ point : K, ‖jet point‖ ≤ bound)
    (hcontrolled : ∀ jet ∈ family, ∀ first second : K,
      dist (jet first) (jet second) ≤ modulus (dist first second)) :
    IsCompact (closure family) := by
  let equiv := ContinuousMap.isometryEquivBoundedOfCompact K (ℝ × (E →L[ℝ] ℝ))
  let boundedFamily := equiv '' family
  have hvalues : ∀ (jet : K →ᵇ (ℝ × (E →L[ℝ] ℝ))) (point : K),
      jet ∈ boundedFamily → jet point ∈ closedBall 0 bound := by
    rintro jet point ⟨original, horiginal, rfl⟩
    exact mem_closedBall_zero_iff.mpr (hbounded original horiginal point)
  have hequicontinuous : Equicontinuous (fun jet : boundedFamily => (jet.val : K → (ℝ × (E →L[ℝ] ℝ)))) := by
    apply Metric.equicontinuous_of_continuity_modulus modulus hmodulus
    intro first second jet
    obtain ⟨original, horiginal, hequal⟩ := jet.property
    rw [← hequal]
    change dist (original first) (original second) ≤ modulus (dist first second)
    exact hcontrolled original horiginal first second
  have hcompact := BoundedContinuousFunction.arzela_ascoli
    (closedBall (0 : ℝ × (E →L[ℝ] ℝ)) bound) (isCompact_closedBall _ _) boundedFamily hvalues hequicontinuous
  have himage : IsCompact (equiv.symm '' closure boundedFamily) :=
    hcompact.image equiv.symm.continuous
  apply himage.of_isClosed_subset isClosed_closure
  apply closure_minimal
  · intro jet hjet
    exact ⟨equiv jet, subset_closure ⟨jet, hjet, rfl⟩, equiv.symm_apply_apply jet⟩
  · exact himage.isClosed

theorem isCompact_closure_in_space_of_common_modulus
    (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (family : Set (Space hconvex hclosure)) (bound : ℝ) (hbound : 0 ≤ bound)
    (modulus : ℝ → ℝ) (hmodulus : Tendsto modulus (𝓝 0) (𝓝 0))
    (hbounded : ∀ jet ∈ family, ∀ point : K, ‖(jet : Ambient K) point‖ ≤ bound)
    (hcontrolled : ∀ jet ∈ family, ∀ first second : K,
      dist ((jet : Ambient K) first) ((jet : Ambient K) second) ≤ modulus (dist first second)) :
    IsCompact (closure family) := by
  have hembedding := (closedSubmodule hconvex hclosure).isClosed.isClosedEmbedding_subtypeVal
  rw [hembedding.isEmbedding.closure_eq_preimage_closure_image]
  apply hembedding.isCompact_preimage
  exact isCompact_closure_of_common_modulus
    ((fun jet : Space hconvex hclosure => (jet : Ambient K)) '' family) bound hbound modulus hmodulus
    (by rintro _ ⟨jet, hjet, rfl⟩ point; exact hbounded jet hjet point)
    (by rintro _ ⟨jet, hjet, rfl⟩ first second; exact hcontrolled jet hjet first second)

theorem exists_compatible_jet_subsequence
    (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (sequence : ℕ → Ambient K) (hsequence : ∀ index, compatible (sequence index))
    (bound : ℝ) (hbound : 0 ≤ bound)
    (modulus : ℝ → ℝ) (hmodulus : Tendsto modulus (𝓝 0) (𝓝 0))
    (hbounded : ∀ index point, ‖sequence index point‖ ≤ bound)
    (hcontrolled : ∀ index first second,
      dist (sequence index first) (sequence index second) ≤ modulus (dist first second)) :
    ∃ limit : Ambient K, compatible limit ∧ ∃ indices : ℕ → ℕ, StrictMono indices ∧
      Tendsto (sequence ∘ indices) atTop (𝓝 limit) ∧
      TendstoUniformlyOn (fun index => scalar (sequence (indices index))) (scalar limit) atTop K ∧
      TendstoUniformlyOn (fun index => derivative (sequence (indices index))) (derivative limit) atTop K := by
  letI : FirstCountableTopology (Ambient K) :=
    (ContinuousMap.isUniformEmbedding_equivBoundedOfCompact
      K (ℝ × (E →L[ℝ] ℝ))).isEmbedding.firstCountableTopology
  have hcompact : IsCompact (closure (range sequence)) :=
    isCompact_closure_of_common_modulus (range sequence) bound hbound modulus hmodulus
      (by rintro _ ⟨index, rfl⟩ point; exact hbounded index point)
      (by rintro _ ⟨index, rfl⟩ first second; exact hcontrolled index first second)
  obtain ⟨limit, _hlimit, indices, hindices, hconvergence⟩ :=
    hcompact.tendsto_subseq (fun index => subset_closure (mem_range_self index))
  refine ⟨limit, compatible_of_tendsto hconvex hclosure (fun index => hsequence (indices index)) hconvergence,
    indices, hindices, hconvergence, scalar_tendstoUniformlyOn hconvergence,
    derivative_tendstoUniformlyOn hconvergence⟩

theorem exists_C1_subsequence_of_uniform_holder
    (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (hunique : UniqueDiffOn ℝ K) (sequence : ℕ → E → ℝ)
    (hsequence : ∀ index, ContDiffOn ℝ 1 (sequence index) K)
    (bound holderConstant exponent : ℝ) (hbound : 0 ≤ bound) (hexponent : 0 < exponent)
    (hbounded : ∀ index point, point ∈ K → |sequence index point| ≤ bound ∧
      ‖fderivWithin ℝ (sequence index) K point‖ ≤ bound)
    (hholder : ∀ index first second, first ∈ K → second ∈ K →
      dist (sequence index first, fderivWithin ℝ (sequence index) K first)
        (sequence index second, fderivWithin ℝ (sequence index) K second) ≤
          holderConstant * dist first second ^ exponent) :
    ∃ limit : E → ℝ, ContDiffOn ℝ 1 limit K ∧ ∃ indices : ℕ → ℕ, StrictMono indices ∧
      TendstoUniformlyOn (sequence ∘ indices) limit atTop K ∧
      TendstoUniformlyOn (fun index => fderivWithin ℝ (sequence (indices index)) K)
        (fderivWithin ℝ limit K) atTop K := by
  let jets := fun index => ofFunction (sequence index) (hsequence index) hunique
  have hmodulus : Tendsto (fun distance : ℝ => holderConstant * distance ^ exponent) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hexponent.ne', mul_zero] using
      (Real.continuousAt_rpow_const 0 exponent (Or.inr hexponent.le)).tendsto.const_mul holderConstant
  obtain ⟨jet, hjet, indices, hindices, _hconverges, hvalues, hderivatives⟩ :=
    exists_compatible_jet_subsequence hconvex hclosure jets
      (fun index => ofFunction_compatible (sequence index) (hsequence index) hunique) bound hbound
      (fun distance : ℝ => holderConstant * distance ^ exponent) hmodulus
      (fun index point => (ContinuousMap.norm_coe_le_norm (jets index) point).trans
        ((ofFunction_norm_le (sequence index) (hsequence index) hunique bound hbound).mpr (hbounded index)))
      (fun index first second => hholder index first second first.property second.property)
  refine ⟨scalar jet, scalar_contDiffOn_one hjet hunique, indices, hindices, ?_, ?_⟩
  · apply hvalues.congr
    exact Eventually.of_forall fun index point hp => by
      simp only [jets, scalar_of_mem _ hp, ofFunction] <;> rfl
  · have hvalue : TendstoUniformlyOn
        (fun index => fderivWithin ℝ (sequence (indices index)) K) (derivative jet) atTop K :=
      hderivatives.congr (Eventually.of_forall fun index point hp => by
        simp only [jets, derivative_of_mem _ hp, ofFunction] <;> rfl)
    exact hvalue.congr_right (fun point hp => (actual_fderivWithin hjet hunique hp).symm)

theorem exists_C1_subsequence_of_derivative_modulus
    (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (hunique : UniqueDiffOn ℝ K) (sequence : ℕ → E → ℝ)
    (hsequence : ∀ index, ContDiffOn ℝ 1 (sequence index) K)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (modulus : ℝ → ℝ) (hmodulus : Tendsto modulus (𝓝 0) (𝓝 0))
    (hbounded : ∀ index point, point ∈ K → |sequence index point| ≤ bound ∧
      ‖fderivWithin ℝ (sequence index) K point‖ ≤ bound)
    (hcontrolled : ∀ index first second, first ∈ K → second ∈ K →
      dist (fderivWithin ℝ (sequence index) K first)
        (fderivWithin ℝ (sequence index) K second) ≤ modulus (dist first second)) :
    ∃ limit : E → ℝ, ContDiffOn ℝ 1 limit K ∧ ∃ indices : ℕ → ℕ, StrictMono indices ∧
      TendstoUniformlyOn (sequence ∘ indices) limit atTop K ∧
      TendstoUniformlyOn (fun index => fderivWithin ℝ (sequence (indices index)) K)
        (fderivWithin ℝ limit K) atTop K := by
  let jets := fun index => ofFunction (sequence index) (hsequence index) hunique
  have hjetModulus : Tendsto (fun distance => max (bound * distance) (modulus distance))
      (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero, max_self] using (tendsto_id.const_mul bound).max hmodulus
  obtain ⟨jet, hjet, indices, hindices, _hconverges, hvalues, hderivatives⟩ :=
    exists_compatible_jet_subsequence hconvex hclosure jets
      (fun index => ofFunction_compatible (sequence index) (hsequence index) hunique) bound hbound
      (fun distance => max (bound * distance) (modulus distance)) hjetModulus
      (fun index point => (ContinuousMap.norm_coe_le_norm (jets index) point).trans
        ((ofFunction_norm_le (sequence index) (hsequence index) hunique bound hbound).mpr (hbounded index)))
      (by
        intro index first second
        apply max_le_max
        · change dist (sequence index (first : E)) (sequence index (second : E)) ≤
            bound * dist (first : E) (second : E)
          have hvalue := hconvex.norm_image_sub_le_of_norm_fderivWithin_le
            (hsequence index).differentiableOn_one
            (fun point hp => (hbounded index point hp).2) second.property first.property
          simpa only [dist_eq_norm] using hvalue
        · exact hcontrolled index first second first.property second.property)
  refine ⟨scalar jet, scalar_contDiffOn_one hjet hunique, indices, hindices, ?_, ?_⟩
  · apply hvalues.congr
    exact Eventually.of_forall fun index point hp => by
      simp only [jets, scalar_of_mem _ hp, ofFunction] <;> rfl
  · have hvalue : TendstoUniformlyOn
        (fun index => fderivWithin ℝ (sequence (indices index)) K) (derivative jet) atTop K :=
      hderivatives.congr (Eventually.of_forall fun index point hp => by
        simp only [jets, derivative_of_mem _ hp, ofFunction] <;> rfl)
    exact hvalue.congr_right (fun point hp => (actual_fderivWithin hjet hunique hp).symm)

theorem exists_C1_subsequence_of_derivative_holder
    (hconvex : Convex ℝ K) (hclosure : closure (interior K) = K)
    (hunique : UniqueDiffOn ℝ K) (sequence : ℕ → E → ℝ)
    (hsequence : ∀ index, ContDiffOn ℝ 1 (sequence index) K)
    (bound holderConstant exponent : ℝ) (hbound : 0 ≤ bound) (hexponent : 0 < exponent)
    (hbounded : ∀ index point, point ∈ K → |sequence index point| ≤ bound ∧
      ‖fderivWithin ℝ (sequence index) K point‖ ≤ bound)
    (hholder : ∀ index first second, first ∈ K → second ∈ K →
      dist (fderivWithin ℝ (sequence index) K first)
        (fderivWithin ℝ (sequence index) K second) ≤ holderConstant * dist first second ^ exponent) :
    ∃ limit : E → ℝ, ContDiffOn ℝ 1 limit K ∧ ∃ indices : ℕ → ℕ, StrictMono indices ∧
      TendstoUniformlyOn (sequence ∘ indices) limit atTop K ∧
      TendstoUniformlyOn (fun index => fderivWithin ℝ (sequence (indices index)) K)
        (fderivWithin ℝ limit K) atTop K := by
  apply exists_C1_subsequence_of_derivative_modulus hconvex hclosure hunique sequence hsequence
    bound hbound (fun distance => holderConstant * distance ^ exponent) ?_ hbounded hholder
  simpa only [Real.zero_rpow hexponent.ne', mul_zero] using
    (Real.continuousAt_rpow_const 0 exponent (Or.inr hexponent.le)).tendsto.const_mul holderConstant

end

end JSPPenrose.CompactC1Jet
