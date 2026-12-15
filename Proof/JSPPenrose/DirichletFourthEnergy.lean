module
public import JSPPenrose.WeightedCutoffEquation
public import JSPPenrose.SpatialHalfSpaceLp
public import JSPPenrose.ConnectionDerivativeBounds
public import JSPPenrose.AxialPrincipalRotation

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
namespace JSPPenrose.LocalLpFreezing
open Filter MeasureTheory Set EllipticPdes.Regularity EllipticPdes.Sobolev
open scoped ENNReal NNReal ContDiff

abbrev posSide : Set E := CompactFlatHessian.spatialPositiveSide 0
abbrev posVolume : Measure E := volume.restrict posSide
theorem measurable_posSide : MeasurableSet posSide :=
  measurableSet_lt measurable_const ((EuclideanSpace.proj (𝕜:=ℝ) 0).continuous.measurable)

theorem dirichlet_fourth_energy :
    ∃ C : ℝ≥0, ∃ δ > (0:ℝ), ∀ (A₀ : Mat) (ell : ℝ), 0 < ell →
      (∀ ξ : E, ell * ‖ξ‖^2 ≤ A₀.toQuadraticForm' ξ) →
      ∀ (A : E → Mat) (s : Set E) (φ : E → ℝ),
        IsCompact s → ContDiff ℝ 2 φ → tsupport φ ⊆ s → (∀ x : E, x 0=0 → φ x=0) →
        (∀ x ∈ posSide, x ∈ s → ‖Elliptic.matrixCLM (A x)-Elliptic.matrixCLM A₀‖ ≤ δ*ell) →
        MemLp (classicalPrincipal A φ) 4 posVolume →
        (∫ x, ‖iteratedFDeriv ℝ 2 φ x‖^(4:ℕ) ∂posVolume) ≤
          (C/ell)^4 * ∫ x, (classicalPrincipal A φ x)^4 ∂posVolume := by
  letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨C,δ,hδ,hfreeze⟩ := CompactFlatHessian.compact_spatial_halfspace_lp (p:=4) (by norm_num) (by norm_num)
  refine ⟨C,δ,hδ,?_⟩
  intro A₀ ell hell hco A s φ hs hφ hsub hzero ha hf
  have heq : CompactFlatHessian.principalValue A φ = -(classicalPrincipal A φ) := by
    funext x
    rw [Pi.neg_apply,classicalPrincipal_eq_partial A hφ.contDiffAt]
    rfl
  have hF := hfreeze 0 A₀ ell hell hco A s φ hs hφ hsub hzero ha (heq ▸ hf.neg)
  change lpNorm (iteratedFDeriv ℝ 2 φ) 4 posVolume ≤ ((C:ℝ)/ell) * lpNorm (CompactFlatHessian.principalValue A φ) 4 posVolume at hF
  rw [heq,lpNorm_neg] at hF
  have h := pow_le_pow_left₀ lpNorm_nonneg hF 4
  rw [mul_pow,lpNorm_four_pow (hφ.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable,
    lpNorm_four_pow hf.aestronglyMeasurable] at h
  simpa only [Real.norm_eq_abs,(by decide : Even 4).pow_abs] using h

theorem dirichlet_weighted_interpolation (j : Fin 3) (u η : E → ℝ)
    (hu : ContDiff ℝ 2 u) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hz : ∀ x : E, x 0 = 0 → u x=0) (M : ℝ) (hb : ∀ x ∈ tsupport η, x∈posSide → |u x|≤M) :
    (∫ x, (η x * partialD j u x)^8 ∂posVolume) ≤
      (16*32^7)*M^8*(∫ x, partialD j η x^8 ∂posVolume) +
      (14*28^3)*M^4*(∫ x, (η x^2 * partialD j (partialD j u) x)^4 ∂posVolume) := by
  have h := ZenodoInterpolation.halfspace_cutoff_gradient_eighth j u η hu hη hc hz hb
  simp_rw [show ∀ x, (M * η x ^ 2 * partialD j (partialD j u) x) ^ 4 =
      M ^ 4 * (η x ^ 2 * partialD j (partialD j u) x) ^ 4 by intro x; ring,
    show ∀ x, (M * partialD j η x) ^ 8 = M ^ 8 * partialD j η x ^ 8 by intro x; ring] at h
  rw [integral_const_mul,integral_const_mul] at h
  dsimp only [posVolume,posSide,CompactFlatHessian.spatialPositiveSide]
  linarith only [h]

end JSPPenrose.LocalLpFreezing
