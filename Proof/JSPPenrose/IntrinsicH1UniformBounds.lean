module

public import JSPPenrose.IntrinsicGradientMagnitude
public import JSPPenrose.IntrinsicValueSupport

/-! Pointwise bounds give a uniform intrinsic H1 bound on a fixed compact truncation. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology NNReal RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance uniformBoundsMeasurableSpace : MeasurableSpace M := borel M
local instance uniformBoundsBorelSpace : BorelSpace M := ⟨rfl⟩

variable (data : SmoothInitialData M) {domain : Set M} (hcompact : IsCompact (closure domain))

theorem norm_sq_eq_value_add_gradient (function : IntrinsicH1 data domain hcompact) :
    ‖function‖ ^ 2 = ‖valueMap data hcompact function‖ ^ 2 +
      ‖gradientMagnitude data hcompact function‖ ^ 2 := by
  rw [gradientMagnitude_norm_sq, dirichletForm_self]
  ring

theorem exists_norm_bound_of_pointwise_bounds :
    ∃ volumeConstant ≥ (0 : ℝ), ∀ heightBound slopeBound : ℝ,
      0 ≤ heightBound → 0 ≤ slopeBound →
      ∀ function : IntrinsicH1 data domain hcompact,
      (∀ᵐ point ∂data.volume, |valueMap data hcompact function point| ≤ heightBound) →
      (∀ᵐ point ∂data.volume, gradientMagnitude data hcompact function point ≤ slopeBound) →
      ‖function‖ ≤ volumeConstant * (heightBound + slopeBound) := by
  let unit := compactRestrictionLp data (closure domain) hcompact (fun _ : M => (1 : ℝ)) continuous_const
  have hunit : (unit : M → ℝ) =ᵐ[data.volume] (closure domain).indicator (fun _ => (1 : ℝ)) :=
    compactRestrictionLp_ae data (closure domain) hcompact (fun _ => 1) continuous_const
  refine ⟨‖unit‖, norm_nonneg _, ?_⟩
  intro heightBound slopeBound hheight hslope function hvalue hgradient
  have hvalueNorm : ‖valueMap data hcompact function‖ ≤ heightBound * ‖unit‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hvalue, hunit, valueMap_zero_off_closure data hcompact function]
      with point hbound hunitPoint hzero
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hunitPoint]
    by_cases hpoint : point ∈ closure domain
    · simpa only [indicator_of_mem hpoint, abs_one, mul_one] using hbound
    · simp only [indicator_of_notMem hpoint, hzero hpoint, abs_zero, mul_zero, le_refl]
  have hgradientNorm : ‖gradientMagnitude data hcompact function‖ ≤ slopeBound * ‖unit‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hgradient, hunit, gradientMagnitude_zero_off_closure data hcompact function,
      gradientMagnitude_nonneg data hcompact function] with point hbound hunitPoint hzero hnonnegative
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hunitPoint, abs_of_nonneg hnonnegative]
    by_cases hpoint : point ∈ closure domain
    · simpa only [indicator_of_mem hpoint, abs_one, mul_one] using hbound
    · simp only [indicator_of_notMem hpoint, hzero hpoint, abs_zero, mul_zero, le_refl]
  have hvalueSquare := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hheight (norm_nonneg unit))).mpr hvalueNorm
  have hgradientSquare := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hslope (norm_nonneg unit))).mpr hgradientNorm
  have hidentity := norm_sq_eq_value_add_gradient data hcompact function
  have hright : 0 ≤ ‖unit‖ * (heightBound + slopeBound) := by positivity
  have hcross : 0 ≤ 2 * heightBound * slopeBound * ‖unit‖ ^ 2 := by positivity
  nlinarith [norm_nonneg function]

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
