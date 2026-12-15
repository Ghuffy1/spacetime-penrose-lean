/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in third_party/elliptic-pde/LICENSE.

The Gårding and Lax-Milgram assembly adapts Form/DivFormGarding.lean and
Existence/DivFormExistence.lean from EllipticPDE commit
c47acceaf985f59e1cf3257ffea077a73ea99dae to an arbitrary closed graph subspace.
-/

module

public import EllipticPdes.Existence.DivFormExistence

/-!
Linear variational solvability on an arbitrary closed subspace of the
Sobolev graph space. This allows a future mixed boundary space to reuse
the existing divergence form. The choice of that space and its boundary
trace interpretation are separate geometric obligations.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace JSPPenrose.ClosedGraphVariational

open EllipticPdes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {domain : Set E}

def shiftedForm (operator : DivForm.FullEllipticOp μ)
    (space : Submodule ℝ (H1Graph μ domain)) (shift : ℝ) :
    space →L[ℝ] space →L[ℝ] ℝ :=
  operator.formOn domain space + shift • ((innerSL ℝ).bilinearComp
    (H1Graph.fnL.comp space.subtypeL) (H1Graph.fnL.comp space.subtypeL) :
      space →L[ℝ] space →L[ℝ] ℝ)

theorem shiftedForm_apply (operator : DivForm.FullEllipticOp μ)
    (space : Submodule ℝ (H1Graph μ domain)) (shift : ℝ) (first second : space) :
    shiftedForm operator space shift first second =
      operator.form domain first second + shift *
        ⟪H1Graph.fnL (first : H1Graph μ domain), H1Graph.fnL (second : H1Graph μ domain)⟫ := by
  simp [shiftedForm]

theorem shiftedForm_coercive_bound (operator : DivForm.FullEllipticOp μ)
    (space : Submodule ℝ (H1Graph μ domain)) (shift : ℝ)
    (hshift : operator.gardingγ ≤ shift) (value : space) :
    operator.lam / 2 * ‖value‖ * ‖value‖ ≤ shiftedForm operator space shift value value := by
  have hlower := operator.form_self_ge (value : H1Graph μ domain)
  have hyoung := DivForm.young_peterPaul (B := operator.Bsup)
    (x := ‖H1Graph.gradL (value : H1Graph μ domain)‖)
    (y := ‖H1Graph.fnL (value : H1Graph μ domain)‖) operator.lam_pos
  have hnorm := H1Graph.norm_sq_eq (value : H1Graph μ domain)
  have hshiftSquare := mul_le_mul_of_nonneg_right hshift
    (sq_nonneg ‖H1Graph.fnL (value : H1Graph μ domain)‖)
  rw [shiftedForm_apply, real_inner_self_eq_norm_sq]
  change operator.lam / 2 * ‖(value : H1Graph μ domain)‖ * ‖(value : H1Graph μ domain)‖ ≤ _
  dsimp only [DivForm.FullEllipticOp.gardingγ] at hshiftSquare
  rw [mul_assoc, ← pow_two, hnorm]
  linarith

theorem existsUnique_shifted_solution (operator : DivForm.FullEllipticOp μ)
    (space : Submodule ℝ (H1Graph μ domain)) (hclosed : IsClosed (space : Set (H1Graph μ domain)))
    (shift : ℝ) (hshift : operator.gardingγ ≤ shift) (source : space →L[ℝ] ℝ) :
    (∃! value : space, ∀ test : space, shiftedForm operator space shift value test = source test) ∧
      ∀ value : space, (∀ test : space, shiftedForm operator space shift value test = source test) →
        ‖value‖ ≤ (operator.lam / 2)⁻¹ * ‖source‖ := by
  let : CompleteSpace space := hclosed.isComplete.completeSpace_coe
  have hpositive : 0 < operator.lam / 2 := half_pos operator.lam_pos
  have hcoercive : IsCoercive (shiftedForm operator space shift) :=
    ⟨operator.lam / 2, hpositive, shiftedForm_coercive_bound operator space shift hshift⟩
  exact ⟨hcoercive.existsUnique_apply_eq source, fun value hvalue =>
    norm_weak_solution_le hpositive (shiftedForm_coercive_bound operator space shift hshift) hvalue⟩

def loadFunctional (space : Submodule ℝ (H1Graph μ domain))
    (source : Lp ℝ 2 (μ.restrict domain)) : space →L[ℝ] ℝ :=
  (innerSL ℝ source).comp (H1Graph.fnL.comp space.subtypeL)

omit [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
theorem loadFunctional_norm_le (space : Submodule ℝ (H1Graph μ domain))
    (source : Lp ℝ 2 (μ.restrict domain)) : ‖loadFunctional space source‖ ≤ ‖source‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg source)
  intro value
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (H1Graph.norm_fnL_le (value : H1Graph μ domain)) (norm_nonneg source))

theorem existsUnique_shifted_solution_L2 (operator : DivForm.FullEllipticOp μ)
    (space : Submodule ℝ (H1Graph μ domain)) (hclosed : IsClosed (space : Set (H1Graph μ domain)))
    (shift : ℝ) (hshift : operator.gardingγ ≤ shift)
    (source : Lp ℝ 2 (μ.restrict domain)) :
    (∃! value : space, ∀ test : space, shiftedForm operator space shift value test =
      ⟪source, H1Graph.fnL (test : H1Graph μ domain)⟫) ∧
      ∀ value : space, (∀ test : space, shiftedForm operator space shift value test =
        ⟪source, H1Graph.fnL (test : H1Graph μ domain)⟫) →
        ‖value‖ ≤ (operator.lam / 2)⁻¹ * ‖source‖ := by
  obtain ⟨hexists, hbound⟩ := existsUnique_shifted_solution operator space hclosed shift hshift
    (loadFunctional space source)
  refine ⟨hexists, fun value hvalue => (hbound value hvalue).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (loadFunctional_norm_le space source)
    (inv_nonneg.mpr (half_pos operator.lam_pos).le)

omit [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
theorem existsUnique_unshifted_solution_of_poincare (operator : DivForm.FullEllipticOp μ)
    (space : Submodule ℝ (H1Graph μ domain)) (hclosed : IsClosed (space : Set (H1Graph μ domain)))
    (htransport : ∀ᵐ point ∂μ.restrict domain, operator.b point = 0)
    (hpotential : ∀ᵐ point ∂μ.restrict domain, 0 ≤ operator.c point)
    (poincare : ℝ) (hpoincare : 0 ≤ poincare)
    (hbound : ∀ value : space,
      ‖H1Graph.fnL (value : H1Graph μ domain)‖ ^ 2 ≤
        poincare * ‖H1Graph.gradL (value : H1Graph μ domain)‖ ^ 2)
    (source : space →L[ℝ] ℝ) :
    (∃! value : space, ∀ test : space, operator.formOn domain space value test = source test) ∧
      ∀ value : space, (∀ test : space, operator.formOn domain space value test = source test) →
        ‖value‖ ≤ (poincare + 1) / operator.lam * ‖source‖ := by
  let : CompleteSpace space := hclosed.isComplete.completeSpace_coe
  have hpositive : 0 < operator.lam / (poincare + 1) :=
    div_pos operator.lam_pos (by linarith)
  have hcoerciveBound (value : space) :
      operator.lam / (poincare + 1) * ‖value‖ * ‖value‖ ≤ operator.formOn domain space value value :=
    H1Graph.coercive_of_energy_le space operator.lam_pos hpoincare
      (fun value => operator.form_self_ge_of_nonneg_restrict htransport hpotential value)
      hbound value
  have hcoercive : IsCoercive (operator.formOn domain space) :=
    ⟨operator.lam / (poincare + 1), hpositive, hcoerciveBound⟩
  refine ⟨hcoercive.existsUnique_apply_eq source, ?_⟩
  intro value hvalue
  simpa only [inv_div] using norm_weak_solution_le hpositive hcoerciveBound hvalue

end JSPPenrose.ClosedGraphVariational
