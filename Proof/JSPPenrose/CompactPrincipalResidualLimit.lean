module

public import JSPPenrose.HilbertVanishingViscosity

/-! A compact value map and a vanishing residual give strong subsequential convergence. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter Metric Set
open scoped Topology RealInnerProductSpace

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

theorem principal_residual_comparison_bound
    (principal : H → H) (embedding : H →L[ℝ] L) (source : H → L)
    (coercivity solutionBound sourceBound : ℝ)
    (hsolutionBound : 0 ≤ solutionBound) (hsourceBound : 0 ≤ sourceBound)
    (first second firstError secondError : H)
    (hfirst : ‖first‖ ≤ solutionBound) (hsecond : ‖second‖ ≤ solutionBound)
    (hfirstSource : ‖source first‖ ≤ sourceBound) (hsecondSource : ‖source second‖ ≤ sourceBound)
    (hmonotone : coercivity * ‖first - second‖ ^ 2 ≤
      inner ℝ (principal first - principal second) (first - second))
    (hfirstEquation : principal first = embedding.adjoint (source first) + firstError)
    (hsecondEquation : principal second = embedding.adjoint (source second) + secondError) :
    coercivity * ‖first - second‖ ^ 2 ≤
      2 * sourceBound * ‖embedding first - embedding second‖ +
        2 * solutionBound * (‖firstError‖ + ‖secondError‖) := by
  have hsourceDifference : ‖source first - source second‖ ≤ 2 * sourceBound :=
    (norm_sub_le _ _).trans (by linarith only [hfirstSource, hsecondSource])
  have hsolutionDifference : ‖first - second‖ ≤ 2 * solutionBound :=
    (norm_sub_le _ _).trans (by linarith only [hfirst, hsecond])
  have hprincipalPair : inner ℝ (principal first - principal second) (first - second) =
      inner ℝ (source first - source second) (embedding first - embedding second) +
        inner ℝ (firstError - secondError) (first - second) := by
    rw [hfirstEquation, hsecondEquation]
    have hsplit : embedding.adjoint (source first) + firstError -
        (embedding.adjoint (source second) + secondError) =
        embedding.adjoint (source first - source second) + (firstError - secondError) := by
      rw [map_sub]
      abel
    rw [hsplit, inner_add_left, ContinuousLinearMap.adjoint_inner_left, map_sub]
  apply hmonotone.trans
  rw [hprincipalPair]
  calc
    _ ≤ |inner ℝ (source first - source second) (embedding first - embedding second)| +
        |inner ℝ (firstError - secondError) (first - second)| :=
      add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ ‖source first - source second‖ * ‖embedding first - embedding second‖ +
        ‖firstError - secondError‖ * ‖first - second‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ (2 * sourceBound) * ‖embedding first - embedding second‖ +
        (‖firstError‖ + ‖secondError‖) * (2 * solutionBound) :=
      add_le_add (mul_le_mul_of_nonneg_right hsourceDifference (norm_nonneg _))
        (mul_le_mul (norm_sub_le _ _) hsolutionDifference (norm_nonneg _) (by positivity))
    _ = _ := by ring

theorem exists_strong_limit_of_compact_value_and_small_residual
    (principal : H → H) (hprincipal : Continuous principal)
    (embedding : H →L[ℝ] L) (hcompact : IsCompactOperator embedding)
    (source : H → L) (hsource : Continuous source)
    (coercivity solutionBound sourceBound : ℝ) (hcoercivity : 0 < coercivity)
    (hsolutionBound : 0 ≤ solutionBound) (hsourceBound : 0 ≤ sourceBound)
    (sequence residual : ℕ → H) (hresidual : Tendsto residual atTop (𝓝 0))
    (hbounded : ∀ index, ‖sequence index‖ ≤ solutionBound)
    (hsourceNorm : ∀ index, ‖source (sequence index)‖ ≤ sourceBound)
    (hmonotone : ∀ first second, coercivity * ‖sequence first - sequence second‖ ^ 2 ≤
      inner ℝ (principal (sequence first) - principal (sequence second)) (sequence first - sequence second))
    (hequation : ∀ index, principal (sequence index) =
      embedding.adjoint (source (sequence index)) + residual index) :
    ∃ indices : ℕ → ℕ, StrictMono indices ∧ ∃ limit : H,
      Tendsto (sequence ∘ indices) atTop (𝓝 limit) ∧ ‖limit‖ ≤ solutionBound ∧
        principal limit = embedding.adjoint (source limit) := by
  have hcompactImage : IsCompact (closure (embedding '' closedBall 0 solutionBound)) :=
    hcompact.isCompact_closure_image_closedBall solutionBound
  have hmember (index : ℕ) : embedding (sequence index) ∈
      closure (embedding '' closedBall 0 solutionBound) :=
    subset_closure ⟨sequence index, by simpa only [mem_closedBall_zero_iff] using hbounded index, rfl⟩
  obtain ⟨valueLimit, _, indices, hindices, hvalueLimit⟩ := hcompactImage.tendsto_subseq hmember
  have hsmallResidual : Tendsto (residual ∘ indices) atTop (𝓝 0) :=
    hresidual.comp hindices.tendsto_atTop
  let error : ℕ × ℕ → ℝ := fun pair =>
    2 * sourceBound * ‖embedding (sequence (indices pair.1)) - embedding (sequence (indices pair.2))‖ +
      2 * solutionBound * (‖residual (indices pair.1)‖ + ‖residual (indices pair.2)‖)
  have fstLimit : Tendsto (Prod.fst : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop := tendsto_fst
  have sndLimit : Tendsto (Prod.snd : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop := tendsto_snd
  have herror : Tendsto error (atTop ×ˢ atTop) (𝓝 0) := by
    have hdifference := ((hvalueLimit.comp fstLimit).sub (hvalueLimit.comp sndLimit)).norm
    have hfirst := (hsmallResidual.comp fstLimit).norm
    have hsecond := (hsmallResidual.comp sndLimit).norm
    simpa only [error, Function.comp_apply, sub_self, norm_zero, mul_zero, add_zero] using
      (hdifference.const_mul (2 * sourceBound)).add
        ((hfirst.add hsecond).const_mul (2 * solutionBound))
  have hsquare (pair : ℕ × ℕ) : ‖sequence (indices pair.1) - sequence (indices pair.2)‖ ^ 2 ≤
      error pair / coercivity := by
    apply (le_div_iff₀ hcoercivity).mpr
    have h := principal_residual_comparison_bound principal embedding source coercivity solutionBound sourceBound
      hsolutionBound hsourceBound (sequence (indices pair.1)) (sequence (indices pair.2))
      (residual (indices pair.1)) (residual (indices pair.2))
      (hbounded _) (hbounded _) (hsourceNorm _) (hsourceNorm _)
      (hmonotone _ _) (hequation _) (hequation _)
    simpa only [error, mul_comm] using h
  have hcauchy : CauchySeq (sequence ∘ indices) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    have hupper : Tendsto (fun pair => Real.sqrt (error pair / coercivity)) (atTop ×ˢ atTop) (𝓝 0) := by
      simpa only [zero_div, Real.sqrt_zero] using (herror.div_const coercivity).sqrt
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (Eventually.of_forall fun pair => ?_) hupper
    simpa only [Function.comp_apply, dist_eq_norm] using Real.le_sqrt_of_sq_le (hsquare pair)
  obtain ⟨limit, hlimit⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlimitBound : ‖limit‖ ≤ solutionBound :=
    le_of_tendsto hlimit.norm (Eventually.of_forall fun index => hbounded (indices index))
  have hleft : Tendsto (fun index => principal (sequence (indices index))) atTop (𝓝 (principal limit)) :=
    hprincipal.continuousAt.tendsto.comp hlimit
  have hright : Tendsto (fun index => embedding.adjoint (source (sequence (indices index))) + residual (indices index))
      atTop (𝓝 (embedding.adjoint (source limit))) := by
    simpa only [Function.comp_apply, add_zero] using
      (embedding.adjoint.continuous.continuousAt.tendsto.comp (hsource.continuousAt.tendsto.comp hlimit)).add hsmallResidual
  have hequal : principal limit = embedding.adjoint (source limit) := by
    apply tendsto_nhds_unique hleft
    exact hright.congr' (Eventually.of_forall fun index => (hequation (indices index)).symm)
  exact ⟨indices, hindices, limit, hlimit, hlimitBound, hequal⟩

end

end JSPPenrose
