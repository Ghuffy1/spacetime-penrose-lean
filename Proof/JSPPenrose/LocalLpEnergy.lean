module
public import JSPPenrose.LocalLpFreezing
public import JSPPenrose.ConnectionDerivativeBounds
public import JSPPenrose.AxialPrincipalRotation

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
namespace JSPPenrose.LocalLpFreezing
open Filter MeasureTheory Set EllipticPdes.Regularity EllipticPdes.Sobolev
open scoped ENNReal NNReal ContDiff

theorem lpNorm_four_pow {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ : Measure X} {f : X → F} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 4 μ ^ (4:ℕ) = ∫ x, ‖f x‖ ^ (4:ℕ) ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_natCast, Real.rpow_ofNat]
  rw [← Real.rpow_mul_natCast (integral_nonneg (fun _ => by positivity))]
  norm_num

theorem partial_gradient_norm_le {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (j : Fin 3) (x : E) :
    ‖fderiv ℝ (partialD j φ) x‖ ≤ ‖iteratedFDeriv ℝ 2 φ x‖ := by
  have hnorm := norm_fderiv_partialDerivative_le (hφ.contDiffAt (x:=x)) j
  rw [← partialD_eq_partialDerivative] at hnorm
  have hH : ‖fderiv ℝ (fderiv ℝ φ) x‖ = ‖iteratedFDeriv ℝ 2 φ x‖ := by
    rw [← norm_iteratedFDeriv_fderiv (n:=1), norm_iteratedFDeriv_one]
  exact hnorm.trans_eq hH

theorem partial_second_abs_le {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (i j : Fin 3) (x : E) :
    |partialD i (partialD j φ) x| ≤ ‖iteratedFDeriv ℝ 2 φ x‖ := by
  have hnorm' := (fderiv ℝ (partialD j φ) x).le_opNorm (EuclideanSpace.single i (1:ℝ))
  simp only [PiLp.norm_single, norm_one, mul_one] at hnorm'
  exact hnorm'.trans (partial_gradient_norm_le hφ j x)

theorem smooth_fourth_energy :
    ∃ C : ℝ≥0, ∃ δ > (0:ℝ), ∀ (A₀ : Mat) (ell : ℝ), 0 < ell →
      (∀ ξ : E, ell * ‖ξ‖^2 ≤ A₀.toQuadraticForm' ξ) →
      ∀ (A : E → Mat) (s : Set E) (φ : E → ℝ),
        IsClosed s → ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ s →
        (∀ᵐ x ∂volume, x ∈ s → ∀ i j, |A x i j - A₀ i j| ≤ δ*ell) →
        MemLp (classicalPrincipal A φ) 4 volume →
        (∫ x, ‖iteratedFDeriv ℝ 2 φ x‖^(4:ℕ)) ≤ (C/ell)^4 * ∫ x, (classicalPrincipal A φ x)^4 := by
  obtain ⟨C,δ,hδ,hfreeze⟩ := smooth_local_freezing
  refine ⟨C,δ,hδ,?_⟩
  intro A₀ ell hell hco A s φ hs hφ hc hsub ha hf
  have h := pow_le_pow_left₀ lpNorm_nonneg (hfreeze A₀ ell hell hco A s φ hs hφ hc hsub ha hf) 4
  rw [mul_pow, lpNorm_four_pow (hφ.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable,
    lpNorm_four_pow hf.aestronglyMeasurable] at h
  simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using h

end JSPPenrose.LocalLpFreezing
