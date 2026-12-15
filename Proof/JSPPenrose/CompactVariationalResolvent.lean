/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in third_party/elliptic-pde/LICENSE.

The total-boundedness and adjoint arguments adapt
EllipticPdes/Fredholm/CompactOperator.lean at commit
c47acceaf985f59e1cf3257ffea077a73ea99dae to maps between two real Hilbert spaces.
-/

module

public import JSPPenrose.ClosedGraphVariationalExistence
public import JSPPenrose.MixedBoundaryGraphSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
A compact function embedding gives a compact variational resolvent into
the energy space. The resolvent is the inverse Lax-Milgram operator
composed with the Hilbert adjoint of the embedding. Its defining equation
is proved for every energy-space test.

The mixed-space specialization assumes compactness of the actual function
embedding. Transferring a Euclidean C1-domain Rellich theorem to the
truncated manifold domains remains a geometric obligation. A product
cylinder with corners requires a corresponding extension argument.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology RealInnerProductSpace

namespace JSPPenrose.ClosedGraphVariational

private theorem totallyBounded_image_of_sq_dist_le
    {X Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {first : X → Y} {second : X → Z} {domain : Set X} {constant : ℝ}
    (hsecond : TotallyBounded (second '' domain))
    (hbound : ∀ x ∈ domain, ∀ y ∈ domain,
      dist (first x) (first y) ^ 2 ≤ constant * dist (second x) (second y)) :
    TotallyBounded (first '' domain) := by
  rw [Metric.totallyBounded_iff]
  intro epsilon hepsilon
  let delta := epsilon ^ 2 / (|constant| + 1)
  have hdelta : 0 < delta := by dsimp only [delta]; positivity
  obtain ⟨centers, hcenters, hfinite, hcover⟩ :=
    Metric.finite_approx_of_totallyBounded hsecond delta hdelta
  obtain ⟨preimages, hpreimages, hpreimagesFinite, hcover⟩ :=
    (Set.exists_subset_image_finite_and
      (p := fun centers => second '' domain ⊆ ⋃ center ∈ centers, Metric.ball center delta)).mp
        ⟨centers, hcenters, hfinite, hcover⟩
  refine ⟨first '' preimages, hpreimagesFinite.image _, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := Set.mem_iUnion₂.mp (hcover ⟨y, hy, rfl⟩)
  refine Set.mem_iUnion₂.mpr ⟨first x, ⟨x, hx, rfl⟩, ?_⟩
  rw [Metric.mem_ball] at hxy ⊢
  apply lt_of_pow_lt_pow_left₀ 2 hepsilon.le
  calc
    dist (first y) (first x) ^ 2 ≤ constant * dist (second y) (second x) :=
      hbound y hy x (hpreimages hx)
    _ ≤ |constant| * delta :=
      (mul_le_mul_of_nonneg_right (le_abs_self constant) dist_nonneg).trans
        (mul_le_mul_of_nonneg_left hxy.le (abs_nonneg constant))
    _ < epsilon ^ 2 := by
      dsimp only [delta]
      have hpositive : 0 < |constant| + 1 := by positivity
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ hpositive).mpr
      nlinarith [sq_pos_of_pos hepsilon]

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

theorem norm_adjoint_apply_sq_le (embedding : H →L[ℝ] L) (value : L) :
    ‖embedding.adjoint value‖ ^ 2 ≤ ‖value‖ * ‖embedding (embedding.adjoint value)‖ := by
  calc
    ‖embedding.adjoint value‖ ^ 2 =
        ⟪embedding.adjoint value, embedding.adjoint value⟫ :=
      (real_inner_self_eq_norm_sq _).symm
    _ = ⟪value, embedding (embedding.adjoint value)⟫ :=
      embedding.adjoint_inner_left _ _
    _ ≤ ‖value‖ * ‖embedding (embedding.adjoint value)‖ := real_inner_le_norm _ _

theorem compact_adjoint_of_compact (embedding : H →L[ℝ] L)
    (hcompact : IsCompactOperator embedding) : IsCompactOperator embedding.adjoint := by
  let adjoint := embedding.adjoint
  have hproduct : TotallyBounded ((embedding.comp adjoint) '' Metric.ball 0 1) :=
    ((hcompact.comp_clm adjoint).isCompact_closure_image_ball 1).totallyBounded.subset subset_closure
  have hadjoint : TotallyBounded (adjoint '' Metric.ball 0 1) :=
    totallyBounded_image_of_sq_dist_le hproduct (constant := 2) (by
      intro first hfirst second hsecond
      have hdifference : ‖first - second‖ ≤ 2 := (norm_sub_le first second).trans (by
        linarith [mem_ball_zero_iff.mp hfirst, mem_ball_zero_iff.mp hsecond])
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
      exact (norm_adjoint_apply_sq_le embedding (first - second)).trans
        (mul_le_mul_of_nonneg_right hdifference (norm_nonneg _)))
  exact (isCompactOperator_iff_isCompact_closure_image_ball adjoint.toLinearMap one_pos).mpr
    (hadjoint.closure.isCompact_of_isComplete isClosed_closure.isComplete)

def variationalResolvent (form : H →L[ℝ] H →L[ℝ] ℝ) (hcoercive : IsCoercive form)
    (embedding : H →L[ℝ] L) : L →L[ℝ] H :=
  hcoercive.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp embedding.adjoint

theorem variationalResolvent_equation (form : H →L[ℝ] H →L[ℝ] ℝ)
    (hcoercive : IsCoercive form) (embedding : H →L[ℝ] L) (source : L) (test : H) :
    form (variationalResolvent form hcoercive embedding source) test = ⟪source, embedding test⟫ := by
  calc
    form (variationalResolvent form hcoercive embedding source) test =
        ⟪hcoercive.continuousLinearEquivOfBilin
          (variationalResolvent form hcoercive embedding source), test⟫ :=
      (hcoercive.continuousLinearEquivOfBilin_apply _ _).symm
    _ = ⟪embedding.adjoint source, test⟫ := by simp [variationalResolvent]
    _ = ⟪source, embedding test⟫ := embedding.adjoint_inner_left _ _

theorem variationalResolvent_unique (form : H →L[ℝ] H →L[ℝ] ℝ)
    (hcoercive : IsCoercive form) (embedding : H →L[ℝ] L) (source : L) (value : H)
    (hequation : ∀ test : H, form value test = ⟪source, embedding test⟫) :
    value = variationalResolvent form hcoercive embedding source := by
  apply hcoercive.continuousLinearEquivOfBilin.injective
  apply ext_inner_right (𝕜 := ℝ)
  intro test
  rw [hcoercive.continuousLinearEquivOfBilin_apply,
    hcoercive.continuousLinearEquivOfBilin_apply, hequation test,
    variationalResolvent_equation]

theorem variationalResolvent_isCompact (form : H →L[ℝ] H →L[ℝ] ℝ)
    (hcoercive : IsCoercive form) (embedding : H →L[ℝ] L)
    (hcompact : IsCompactOperator embedding) :
    IsCompactOperator (variationalResolvent form hcoercive embedding) :=
  (compact_adjoint_of_compact embedding hcompact).clm_comp
    hcoercive.continuousLinearEquivOfBilin.symm.toContinuousLinearMap

open EllipticPdes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {measure : Measure E} [IsFiniteMeasureOnCompacts measure] {domain : Set E}

theorem exists_compact_unshifted_resolvent_of_poincare
    (operator : DivForm.FullEllipticOp measure)
    (space : Submodule ℝ (H1Graph measure domain))
    (hclosed : IsClosed (space : Set (H1Graph measure domain)))
    (htransport : ∀ᵐ point ∂measure.restrict domain, operator.b point = 0)
    (hpotential : ∀ᵐ point ∂measure.restrict domain, 0 ≤ operator.c point)
    (poincare : ℝ) (hpoincare : 0 ≤ poincare)
    (hbound : ∀ value : space,
      ‖H1Graph.fnL (value : H1Graph measure domain)‖ ^ 2 ≤
        poincare * ‖H1Graph.gradL (value : H1Graph measure domain)‖ ^ 2)
    (hcompact : IsCompactOperator (H1Graph.fnL.comp space.subtypeL)) :
    ∃ resolvent : Lp ℝ 2 (measure.restrict domain) →L[ℝ] space,
      IsCompactOperator resolvent ∧
      (∀ source test, operator.formOn domain space (resolvent source) test =
        ⟪source, H1Graph.fnL (test : H1Graph measure domain)⟫) ∧
      (∀ source (value : space),
        (∀ test : space, operator.formOn domain space value test =
          ⟪source, H1Graph.fnL (test : H1Graph measure domain)⟫) → value = resolvent source) ∧
      ∀ source, ‖resolvent source‖ ≤ (poincare + 1) / operator.lam * ‖source‖ := by
  letI : CompleteSpace space := hclosed.isComplete.completeSpace_coe
  have hcoerciveBound (value : space) :
      operator.lam / (poincare + 1) * ‖value‖ * ‖value‖ ≤ operator.formOn domain space value value :=
    H1Graph.coercive_of_energy_le space operator.lam_pos hpoincare
      (fun value => operator.form_self_ge_of_nonneg_restrict htransport hpotential value) hbound value
  have hcoercive : IsCoercive (operator.formOn domain space) :=
    ⟨operator.lam / (poincare + 1), div_pos operator.lam_pos (by linarith), hcoerciveBound⟩
  let embedding : space →L[ℝ] Lp ℝ 2 (measure.restrict domain) := H1Graph.fnL.comp space.subtypeL
  let resolvent := variationalResolvent (operator.formOn domain space) hcoercive embedding
  have hequation (source : Lp ℝ 2 (measure.restrict domain)) (test : space) :
      operator.formOn domain space (resolvent source) test =
        ⟪source, H1Graph.fnL (test : H1Graph measure domain)⟫ :=
    variationalResolvent_equation (operator.formOn domain space) hcoercive embedding source test
  refine ⟨resolvent, variationalResolvent_isCompact _ _ embedding hcompact, hequation, ?_, ?_⟩
  · intro source value hvalue
    exact variationalResolvent_unique _ hcoercive embedding source value hvalue
  · intro source
    obtain ⟨_, hnorm⟩ := existsUnique_unshifted_solution_of_poincare operator space hclosed
      htransport hpotential poincare hpoincare hbound (loadFunctional space source)
    exact (hnorm (resolvent source) (hequation source)).trans
      (mul_le_mul_of_nonneg_left (loadFunctional_norm_le space source)
        (div_nonneg (by linarith) operator.lam_pos.le))

end JSPPenrose.ClosedGraphVariational

namespace JSPPenrose.MixedBoundaryGraph

open EllipticPdes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {measure : Measure E} [measure.IsAddHaarMeasure]

theorem exists_compact_linear_resolvent
    (domain : Set E) (hopen : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    (dirichlet : Set E) (operator : DivForm.FullEllipticOp measure)
    (htransport : ∀ᵐ point ∂measure.restrict domain, operator.b point = 0)
    (hpotential : ∀ᵐ point ∂measure.restrict domain, 0 ≤ operator.c point)
    (poincare : ℝ) (hpoincare : 0 ≤ poincare)
    (hbound : ∀ value : space (measure := measure) domain hopen hbounded dirichlet,
      ‖H1Graph.fnL (value : H1Graph measure domain)‖ ^ 2 ≤
        poincare * ‖H1Graph.gradL (value : H1Graph measure domain)‖ ^ 2)
    (hcompact : IsCompactOperator
      (H1Graph.fnL.comp (space (measure := measure) domain hopen hbounded dirichlet).subtypeL)) :
    ∃ resolvent : Lp ℝ 2 (measure.restrict domain) →L[ℝ]
      space (measure := measure) domain hopen hbounded dirichlet,
      IsCompactOperator resolvent ∧
      (∀ source test, operator.formOn domain (space domain hopen hbounded dirichlet)
        (resolvent source) test = ⟪source, H1Graph.fnL (test : H1Graph measure domain)⟫) ∧
      (∀ source, ‖resolvent source‖ ≤ (poincare + 1) / operator.lam * ‖source‖) ∧
      ∀ source, HasWeakFDerivOn ⟨domain, hopen⟩
        (H1Graph.fnL (resolvent source : H1Graph measure domain))
        (fun point => innerSL ℝ (H1Graph.gradL (resolvent source : H1Graph measure domain) point))
        measure := by
  obtain ⟨resolvent, hresolvent, hequation, _, hnorm⟩ :=
    ClosedGraphVariational.exists_compact_unshifted_resolvent_of_poincare operator
      (space domain hopen hbounded dirichlet) (isClosed_space domain hopen hbounded dirichlet)
      htransport hpotential poincare hpoincare hbound hcompact
  exact ⟨resolvent, hresolvent, hequation, hnorm, fun source =>
    mem_space_hasWeakFDerivOn domain hopen hbounded dirichlet (resolvent source).property⟩

end JSPPenrose.MixedBoundaryGraph
