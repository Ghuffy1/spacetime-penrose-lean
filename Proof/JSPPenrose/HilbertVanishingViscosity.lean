module

public import JSPPenrose.CompactMonotoneExistence
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Cauchy

/-! Compact value maps and coercivity along a bounded solution sequence give a strong viscosity limit. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter Metric Set
open scoped Topology RealInnerProductSpace

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

private theorem viscosity_comparison_bound
    (principal correction : H → H) (embedding : H →L[ℝ] L) (source : H → L)
    (coercivity solutionBound sourceBound correctionBound : ℝ)
    (hsolutionBound : 0 ≤ solutionBound) (hsourceBound : 0 ≤ sourceBound)
    (hcorrectionBound : 0 ≤ correctionBound)
    (first second : H) (firstViscosity secondViscosity : ℝ)
    (hfirst : ‖first‖ ≤ solutionBound) (hsecond : ‖second‖ ≤ solutionBound)
    (hfirstSource : ‖source first‖ ≤ sourceBound) (hsecondSource : ‖source second‖ ≤ sourceBound)
    (hfirstCorrection : ‖correction first‖ ≤ correctionBound)
    (hsecondCorrection : ‖correction second‖ ≤ correctionBound)
    (hmonotone : coercivity * ‖first - second‖ ^ 2 ≤
      inner ℝ (principal first - principal second) (first - second))
    (hfirstEquation : principal first + firstViscosity • correction first = embedding.adjoint (source first))
    (hsecondEquation : principal second + secondViscosity • correction second = embedding.adjoint (source second)) :
    coercivity * ‖first - second‖ ^ 2 ≤
      2 * sourceBound * ‖embedding first - embedding second‖ +
        (2 * solutionBound * correctionBound) * (|firstViscosity| + |secondViscosity|) := by
  have hsourceDifference : ‖source first - source second‖ ≤ 2 * sourceBound :=
    (norm_sub_le _ _).trans (by linarith only [hfirstSource, hsecondSource])
  have hsolutionDifference : ‖first - second‖ ≤ 2 * solutionBound :=
    (norm_sub_le _ _).trans (by linarith only [hfirst, hsecond])
  have hcorrectionDifference :
      ‖firstViscosity • correction first - secondViscosity • correction second‖ ≤
        (|firstViscosity| + |secondViscosity|) * correctionBound := by
    calc
      _ ≤ ‖firstViscosity • correction first‖ + ‖secondViscosity • correction second‖ := norm_sub_le _ _
      _ = |firstViscosity| * ‖correction first‖ + |secondViscosity| * ‖correction second‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |firstViscosity| * correctionBound + |secondViscosity| * correctionBound :=
        add_le_add (mul_le_mul_of_nonneg_left hfirstCorrection (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hsecondCorrection (abs_nonneg _))
      _ = _ := by ring
  have hprincipalPair : inner ℝ (principal first - principal second) (first - second) =
      inner ℝ (source first - source second) (embedding first - embedding second) -
        inner ℝ (firstViscosity • correction first - secondViscosity • correction second) (first - second) := by
    have hprincipal : principal first - principal second =
        embedding.adjoint (source first - source second) -
          (firstViscosity • correction first - secondViscosity • correction second) := by
      rw [map_sub]
      rw [← hfirstEquation, ← hsecondEquation]
      abel
    rw [hprincipal, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, map_sub]
  apply hmonotone.trans
  rw [hprincipalPair]
  calc
    _ ≤ |inner ℝ (source first - source second) (embedding first - embedding second)| +
        |inner ℝ (firstViscosity • correction first - secondViscosity • correction second) (first - second)| :=
      by linarith only [le_abs_self (inner ℝ (source first - source second)
        (embedding first - embedding second)), neg_le_abs (inner ℝ
        (firstViscosity • correction first - secondViscosity • correction second) (first - second))]
    _ ≤ ‖source first - source second‖ * ‖embedding first - embedding second‖ +
        ‖firstViscosity • correction first - secondViscosity • correction second‖ * ‖first - second‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ (2 * sourceBound) * ‖embedding first - embedding second‖ +
        ((|firstViscosity| + |secondViscosity|) * correctionBound) * (2 * solutionBound) :=
      add_le_add (mul_le_mul_of_nonneg_right hsourceDifference (norm_nonneg _))
        (mul_le_mul hcorrectionDifference hsolutionDifference (norm_nonneg _) (by positivity))
    _ = _ := by ring

theorem exists_strong_vanishing_viscosity_limit
    (principal correction : H → H) (hprincipal : Continuous principal)
    (embedding : H →L[ℝ] L) (hcompact : IsCompactOperator embedding)
    (source : H → L) (hsource : Continuous source)
    (coercivity solutionBound sourceBound correctionBound : ℝ) (hcoercivity : 0 < coercivity)
    (hsolutionBound : 0 ≤ solutionBound) (hsourceBound : 0 ≤ sourceBound)
    (hcorrectionBound : 0 ≤ correctionBound)
    (viscosity : ℕ → ℝ) (hviscosity : Tendsto viscosity atTop (𝓝 0))
    (sequence : ℕ → H)
    (hbounded : ∀ index, ‖sequence index‖ ≤ solutionBound)
    (hsourceNorm : ∀ index, ‖source (sequence index)‖ ≤ sourceBound)
    (hcorrectionNorm : ∀ index, ‖correction (sequence index)‖ ≤ correctionBound)
    (hmonotone : ∀ first second, coercivity * ‖sequence first - sequence second‖ ^ 2 ≤
      inner ℝ (principal (sequence first) - principal (sequence second)) (sequence first - sequence second))
    (hequation : ∀ index, principal (sequence index) + viscosity index • correction (sequence index) =
      embedding.adjoint (source (sequence index))) :
    ∃ indices : ℕ → ℕ, StrictMono indices ∧ ∃ limit : H,
      Tendsto (sequence ∘ indices) atTop (𝓝 limit) ∧ ‖limit‖ ≤ solutionBound ∧
        principal limit = embedding.adjoint (source limit) := by
  have hcompactImage : IsCompact (closure (embedding '' closedBall 0 solutionBound)) :=
    hcompact.isCompact_closure_image_closedBall solutionBound
  have hmember (index : ℕ) : embedding (sequence index) ∈
      closure (embedding '' closedBall 0 solutionBound) :=
    subset_closure ⟨sequence index, by simpa only [mem_closedBall_zero_iff] using hbounded index, rfl⟩
  obtain ⟨valueLimit, _, indices, hindices, hvalueLimit⟩ := hcompactImage.tendsto_subseq hmember
  have hsmallViscosity : Tendsto (fun index => viscosity (indices index)) atTop (𝓝 0) :=
    hviscosity.comp hindices.tendsto_atTop
  let error : ℕ × ℕ → ℝ := fun pair =>
    2 * sourceBound * ‖embedding (sequence (indices pair.1)) - embedding (sequence (indices pair.2))‖ +
      (2 * solutionBound * correctionBound) *
        (|viscosity (indices pair.1)| + |viscosity (indices pair.2)|)
  have herror : Tendsto error (atTop ×ˢ atTop) (𝓝 0) := by
    have fstNat : Tendsto (Prod.fst : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop := tendsto_fst
    have sndNat : Tendsto (Prod.snd : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop := tendsto_snd
    have hdifference := ((hvalueLimit.comp fstNat).sub (hvalueLimit.comp sndNat)).norm
    have hfirst := (hsmallViscosity.comp fstNat).abs
    have hsecond := (hsmallViscosity.comp sndNat).abs
    simpa only [error, Function.comp_apply, sub_self, norm_zero, abs_zero, mul_zero, add_zero] using
      (hdifference.const_mul (2 * sourceBound)).add
        ((hfirst.add hsecond).const_mul (2 * solutionBound * correctionBound))
  have hsquare (pair : ℕ × ℕ) : ‖sequence (indices pair.1) - sequence (indices pair.2)‖ ^ 2 ≤
      error pair / coercivity := by
    apply (le_div_iff₀ hcoercivity).mpr
    have h := viscosity_comparison_bound principal correction embedding source
      coercivity solutionBound sourceBound correctionBound hsolutionBound hsourceBound hcorrectionBound
      (sequence (indices pair.1)) (sequence (indices pair.2))
      (viscosity (indices pair.1)) (viscosity (indices pair.2))
      (hbounded _) (hbounded _) (hsourceNorm _) (hsourceNorm _)
      (hcorrectionNorm _) (hcorrectionNorm _) (hmonotone _ _) (hequation _) (hequation _)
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
  have hcorrectionLimit : Tendsto
      (fun index => viscosity (indices index) • correction (sequence (indices index))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hupper : Tendsto (fun index => |viscosity (indices index)| * correctionBound) atTop (𝓝 0) := by
      simpa only [abs_zero, zero_mul] using hsmallViscosity.abs.mul_const correctionBound
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun index => ?_) hupper
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hcorrectionNorm _) (abs_nonneg _)
  have hleft : Tendsto (fun index => principal (sequence (indices index)) +
      viscosity (indices index) • correction (sequence (indices index))) atTop (𝓝 (principal limit)) := by
    simpa only [add_zero, Function.comp_apply] using
      (hprincipal.continuousAt.tendsto.comp hlimit).add hcorrectionLimit
  have hright : Tendsto (fun index => embedding.adjoint (source (sequence (indices index)))) atTop
      (𝓝 (embedding.adjoint (source limit))) :=
    embedding.adjoint.continuous.continuousAt.tendsto.comp (hsource.continuousAt.tendsto.comp hlimit)
  have hequal : principal limit = embedding.adjoint (source limit) := by
    apply tendsto_nhds_unique hleft
    exact hright.congr' (Eventually.of_forall fun index => (hequation (indices index)).symm)
  exact ⟨indices, hindices, limit, hlimit, hlimitBound, hequal⟩

end

end JSPPenrose
