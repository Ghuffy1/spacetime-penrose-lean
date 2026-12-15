module

public import JSPPenrose.IntrinsicGradientMagnitude
public import JSPPenrose.IntrinsicPoincare
public import JSPPenrose.IntrinsicH1Compactness
public import JSPPenrose.CompactLpSmallSets

/-!
The compact intrinsic value embedding gives a uniform small-set estimate
in terms of the scalar gradient magnitude. The estimate applies to the
actual asymptotic-end truncations using their proved Poincare inequality.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal NNReal RealInnerProductSpace

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicSmallSetMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicSmallSetBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_small_set_gradient_bound_of_poincare
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (poincare : ℝ) (hpoincare : 0 ≤ poincare)
    (hpoincareBound : ∀ value : IntrinsicH1 data domain hcompact,
      ‖valueMap data hcompact value‖ ^ 2 ≤ poincare * ‖gradientMagnitude data hcompact value‖ ^ 2)
    (hcompactValue : IsCompactOperator (valueMap data hcompact))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ value : IntrinsicH1 data domain hcompact,
      ∀ subset : Set M, data.volume subset ≤ ENNReal.ofReal delta →
        (eLpNorm (valueMap data hcompact value : M → ℝ) 2 (data.volume.restrict subset)).toReal ≤
          epsilon * ‖gradientMagnitude data hcompact value‖ := by
  let embedding := valueMap data hcompact
  obtain ⟨delta, hdelta, hsmall⟩ := exists_small_set_eLpNorm_bound_of_isCompact
    (hcompactValue.isCompact_closure_image_closedBall (poincare + 1)) hepsilon
  refine ⟨delta, hdelta, ?_⟩
  intro value subset hmeasure
  let gradientNorm := ‖gradientMagnitude data hcompact value‖
  by_cases hzero : gradientNorm = 0
  · have hvalueZero : valueMap data hcompact value = 0 := by
      apply norm_eq_zero.mp
      have h := hpoincareBound value
      change ‖valueMap data hcompact value‖ ^ 2 ≤ poincare * gradientNorm ^ 2 at h
      rw [hzero] at h
      nlinarith [norm_nonneg (valueMap data hcompact value)]
    change (eLpNorm (valueMap data hcompact value : M → ℝ) 2
      (data.volume.restrict subset)).toReal ≤ epsilon * gradientNorm
    rw [hvalueZero, hzero, mul_zero]
    have hzeroAE : ((0 : Lp ℝ 2 data.volume) : M → ℝ)
        =ᵐ[data.volume.restrict subset] (0 : M → ℝ) :=
      (Lp.coeFn_zero ℝ 2 data.volume).filter_mono (ae_mono Measure.restrict_le_self)
    rw [eLpNorm_congr_ae hzeroAE, eLpNorm_zero, ENNReal.toReal_zero]
  have hgradientPositive : 0 < gradientNorm := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  let normalized : IntrinsicH1 data domain hcompact := gradientNorm⁻¹ • value
  have hnormalizedGradient : ‖gradientMagnitude data hcompact normalized‖ = 1 := by
    change ‖gradientMagnitude data hcompact (gradientNorm⁻¹ • value)‖ = 1
    rw [gradientMagnitude_smul, norm_smul, Real.norm_eq_abs, abs_abs,
      abs_of_pos (inv_pos.mpr hgradientPositive)]
    exact inv_mul_cancel₀ hzero
  have hnormalizedNorm : ‖normalized‖ ≤ poincare + 1 := by
    have hp := hpoincareBound normalized
    rw [hnormalizedGradient] at hp
    have hnorm := gradientMagnitude_norm_sq data hcompact normalized
    rw [hnormalizedGradient, dirichletForm_self] at hnorm
    nlinarith [norm_nonneg normalized, sq_nonneg poincare]
  have hsmallNormalized := hsmall (embedding normalized)
    (subset_closure (mem_image_of_mem embedding (mem_closedBall_zero_iff.mpr hnormalizedNorm)))
    subset hmeasure
  have hnormalizedValue : (valueMap data hcompact normalized : M → ℝ)
      =ᵐ[data.volume.restrict subset]
        gradientNorm⁻¹ • (valueMap data hcompact value : M → ℝ) := by
    change (valueMap data hcompact (gradientNorm⁻¹ • value) : M → ℝ) =ᵐ[_] _
    rw [map_smul]
    exact (Lp.coeFn_smul gradientNorm⁻¹ (valueMap data hcompact value)).filter_mono
      (ae_mono Measure.restrict_le_self)
  change (eLpNorm (valueMap data hcompact normalized : M → ℝ) 2
    (data.volume.restrict subset)).toReal ≤ epsilon at hsmallNormalized
  rw [eLpNorm_congr_ae hnormalizedValue, eLpNorm_const_smul, ENNReal.toReal_mul,
    eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hgradientPositive)] at hsmallNormalized
  have hmul := mul_le_mul_of_nonneg_left hsmallNormalized hgradientPositive.le
  have hcancel (quantity : ℝ) : gradientNorm * (gradientNorm⁻¹ * quantity) = quantity := by
    rw [← mul_assoc, mul_inv_cancel₀ hzero, one_mul]
  rw [hcancel] at hmul
  change (eLpNorm (valueMap data hcompact value : M → ℝ) 2
    (data.volume.restrict subset)).toReal ≤ epsilon * gradientNorm
  exact hmul.trans_eq (mul_comm _ _)

theorem exists_small_set_gradient_bound_on_actual_truncation [ConnectedSpace M]
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (radius : ℝ) (hradius : endChart.radius ≤ radius)
    (hcompact : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ value : IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact,
        ∀ subset : Set M, data.volume subset ≤ ENNReal.ofReal delta →
          (eLpNorm (valueMap data hcompact value : M → ℝ) 2 (data.volume.restrict subset)).toReal ≤
            epsilon * ‖gradientMagnitude data hcompact value‖ := by
  have hcompactValue := isCompactOperator_valueMap endChart data hcompact
  obtain ⟨constant, hconstant, hpoincare⟩ :=
    exists_poincare_of_compact_value_on_actual_truncation data endChart hdecay hcore
      radius hradius hcompact hcompactValue
  apply exists_small_set_gradient_bound_of_poincare data hcompact constant hconstant.le
    (fun value => ?_) hcompactValue hepsilon
  rw [gradientMagnitude_norm_sq]
  exact hpoincare value

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
