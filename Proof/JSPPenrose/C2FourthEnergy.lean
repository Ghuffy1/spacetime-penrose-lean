module
public import JSPPenrose.WeightedCutoffEquation
public import JSPPenrose.LocalLpEstimate
public import JSPPenrose.ConnectionDerivativeBounds
public import JSPPenrose.AxialPrincipalRotation

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
namespace JSPPenrose.LocalLpFreezing
open Filter MeasureTheory Set EllipticPdes.Regularity EllipticPdes.Sobolev
open scoped ENNReal NNReal ContDiff

theorem c2_fourth_energy :
    ∃ C : ℝ≥0, ∃ δ > (0:ℝ), ∀ (A₀ : Mat) (ell : ℝ), 0 < ell →
      (∀ ξ : E, ell * ‖ξ‖^2 ≤ A₀.toQuadraticForm' ξ) →
      ∀ (A : E → Mat) (s : Set E) (φ : E → ℝ),
        IsCompact s → ContDiff ℝ 2 φ → tsupport φ ⊆ s →
        (∀ᵐ x ∂volume, x ∈ s → ∀ i j, |A x i j - A₀ i j| ≤ δ*ell) →
        MemLp (classicalPrincipal A φ) 4 volume →
        (∫ x, ‖iteratedFDeriv ℝ 2 φ x‖^(4:ℕ)) ≤ (C/ell)^4 * ∫ x, (classicalPrincipal A φ x)^4 := by
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨C,δ,hδ,hfreeze⟩ := CompactFlatHessian.compact_c2_frozen_lp (p:=4) (by norm_num) (by norm_num)
  refine ⟨C,δ,hδ,?_⟩
  intro A₀ ell hell hco A s φ hs hφ hsub ha hf
  have heq : CompactFlatHessian.principalValue A φ = -(classicalPrincipal A φ) := by
    funext x
    rw [Pi.neg_apply,classicalPrincipal_eq_partial A hφ.contDiffAt]
    rfl
  have hF := hfreeze A₀ ell hell hco A s φ hs hφ hsub ha (heq ▸ hf.neg)
  rw [heq,lpNorm_neg] at hF
  have h := pow_le_pow_left₀ lpNorm_nonneg hF 4
  rw [mul_pow, lpNorm_four_pow (hφ.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable,
    lpNorm_four_pow hf.aestronglyMeasurable] at h
  simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using h

end JSPPenrose.LocalLpFreezing
