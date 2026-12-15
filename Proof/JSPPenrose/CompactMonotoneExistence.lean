module

public import JSPPenrose.StronglyMonotoneInverse
public import JSPPenrose.CompactVariationalResolvent
public import JSPPenrose.HilbertSchaefer

/-!
A strongly monotone Lipschitz principal map and a bounded continuous
source give a weak solution when the source pairing is compact.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Set Metric
open scoped RealInnerProductSpace

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

theorem exists_monotone_principal_with_compact_source
    (principal : H → H) (coercivity lipschitz : ℝ)
    (hcoercivity : 0 < coercivity) (hlipschitz : 0 ≤ lipschitz)
    (hmonotone : ∀ first second, coercivity * ‖first - second‖ ^ 2 ≤
      inner ℝ (principal first - principal second) (first - second))
    (hprincipalBound : ∀ first second,
      ‖principal first - principal second‖ ≤ lipschitz * ‖first - second‖)
    (embedding : H →L[ℝ] L) (hembedding : IsCompactOperator embedding)
    (source : H → L) (hcontinuous : Continuous source)
    (bound : ℝ) (hbound : 0 ≤ bound) (hsource : ∀ value, ‖source value‖ ≤ bound) :
    ∃ value : H, ∀ test : H,
      inner ℝ (principal value) test = inner ℝ (source value) (embedding test) := by
  obtain ⟨inverse, hright, hleft, hinverse⟩ :=
    exists_lipschitz_inverse_of_stronglyMonotone principal coercivity lipschitz
      hcoercivity hlipschitz hmonotone hprincipalBound
  let forcing : H → H := fun value => embedding.adjoint (source value)
  let fixedMap : H → H := inverse ∘ forcing
  have hforcingContinuous : Continuous forcing := embedding.adjoint.continuous.comp hcontinuous
  have hforcingBound (value : H) : ‖forcing value‖ ≤ ‖embedding.adjoint‖ * bound :=
    (embedding.adjoint.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hsource value) (norm_nonneg _))
  have hfixedBound (value : H) :
      ‖fixedMap value‖ ≤ coercivity⁻¹ * (‖embedding.adjoint‖ * bound) + ‖inverse 0‖ := by
    have hdifference := hinverse.norm_sub_le (forcing value) 0
    rw [sub_zero] at hdifference
    have hsum := norm_add_le (inverse (forcing value) - inverse 0) (inverse 0)
    rw [sub_add_cancel] at hsum
    exact hsum.trans (add_le_add (hdifference.trans
      (mul_le_mul_of_nonneg_left (hforcingBound value) (inv_pos.mpr hcoercivity).le)) le_rfl)
  have hcompactMap : ∀ bounded : Set H, Bornology.IsBounded bounded →
      IsCompact (closure (fixedMap '' bounded)) := by
    intro bounded _
    have hsourceBounded : Bornology.IsBounded (source '' bounded) := by
      apply isBounded_iff_forall_norm_le.mpr
      refine ⟨bound, ?_⟩
      rintro _ ⟨value, _, rfl⟩
      exact hsource value
    have hadjoint := ClosedGraphVariational.compact_adjoint_of_compact embedding hembedding
    have hforcingCompact : IsCompact (closure (forcing '' bounded)) := by
      have hcompact := hadjoint.isCompact_closure_image_of_bounded hsourceBounded
      have hequal : embedding.adjoint '' (source '' bounded) = forcing '' bounded := by
        simp only [image_image, forcing, Function.comp_def]
      change IsCompact (closure (embedding.adjoint '' (source '' bounded))) at hcompact
      rw [hequal] at hcompact
      exact hcompact
    apply (hforcingCompact.image hinverse.continuous).closure_of_subset
    rintro _ ⟨value, hvalue, rfl⟩
    exact ⟨forcing value, subset_closure ⟨value, hvalue, rfl⟩, rfl⟩
  obtain ⟨value, hfixed⟩ := HilbertFixedPoint.schaefer fixedMap
    (hinverse.continuous.comp hforcingContinuous) hcompactMap
    (coercivity⁻¹ * (‖embedding.adjoint‖ * bound) + ‖inverse 0‖) (by
      intro value scale hscale hscaled
      rw [hscaled, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale.1]
      exact (mul_le_mul_of_nonneg_left (hfixedBound value) hscale.1).trans
        (mul_le_of_le_one_left (by positivity) hscale.2))
  refine ⟨value, ?_⟩
  have hprincipal := hright (forcing value)
  change principal (fixedMap value) = forcing value at hprincipal
  rw [hfixed] at hprincipal
  intro test
  rw [hprincipal]
  exact embedding.adjoint_inner_left test (source value)

end

end JSPPenrose
