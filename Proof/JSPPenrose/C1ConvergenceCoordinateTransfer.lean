module

public import JSPPenrose.CoordinateFirstJetTransfer

/-!
Compact C1 convergence passes through a fixed C1 coordinate change.
The derivative estimate uses the uniform bound for that fixed change.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Metric Set
open scoped Topology ContDiff

theorem tendstoUniformlyOn_comp_mapsTo
    {source target : Set SpatialPoint} {sequence : ℕ → SpatialPoint → ℝ}
    {limit : SpatialPoint → ℝ} (change : SpatialPoint → SpatialPoint)
    (hmaps : MapsTo change source target)
    (hconvergence : TendstoUniformlyOn sequence limit atTop target) :
    TendstoUniformlyOn (fun index => sequence index ∘ change) (limit ∘ change) atTop source := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconvergence epsilon hepsilon] with index hindex
  intro point hpoint
  exact hindex (change point) (hmaps hpoint)

theorem C1_convergence_compact_coordinate_transfer
    (source target : Set SpatialPoint) (hcompact : IsCompact source)
    (hunique : UniqueDiffOn ℝ source)
    (change : SpatialPoint → SpatialPoint) (hchange : ContDiffOn ℝ 1 change source)
    (hmaps : MapsTo change source target)
    (sequence : ℕ → SpatialPoint → ℝ) (limit : SpatialPoint → ℝ)
    (hsequence : ∀ᶠ index in atTop, ContDiffOn ℝ 1 (sequence index) target)
    (hlimit : ContDiffOn ℝ 1 limit target)
    (hvalue : TendstoUniformlyOn sequence limit atTop target)
    (hderivative : TendstoUniformlyOn
      (fun index => fderivWithin ℝ (sequence index) target)
      (fderivWithin ℝ limit target) atTop target) :
    TendstoUniformlyOn (fun index => sequence index ∘ change) (limit ∘ change) atTop source ∧
      TendstoUniformlyOn
        (fun index => fderivWithin ℝ (sequence index ∘ change) source)
        (fderivWithin ℝ (limit ∘ change) source) atTop source := by
  refine ⟨tendstoUniformlyOn_comp_mapsTo change hmaps hvalue, ?_⟩
  obtain ⟨rawBound, hrawBound⟩ := hcompact.exists_bound_of_continuousOn
    (hchange.continuousOn_fderivWithin hunique le_rfl)
  let bound := max 1 rawBound
  have hboundPositive : 0 < bound := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound (point : SpatialPoint) (hpoint : point ∈ source) :
      ‖fderivWithin ℝ change source point‖ ≤ bound :=
    (hrawBound point hpoint).trans (le_max_right _ _)
  have hformulaLimit (point : SpatialPoint) (hpoint : point ∈ source) :
      fderivWithin ℝ (limit ∘ change) source point =
        (fderivWithin ℝ limit target (change point)).comp (fderivWithin ℝ change source point) :=
    fderivWithin_comp point (hlimit.differentiableOn_one _ (hmaps hpoint))
      (hchange.differentiableOn_one point hpoint) hmaps (hunique point hpoint)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  filter_upwards [hsequence,
    Metric.tendstoUniformlyOn_iff.mp hderivative (epsilon / bound) (div_pos hepsilon hboundPositive)]
    with index hindex hclose
  intro point hpoint
  have hformulaSequence : fderivWithin ℝ (sequence index ∘ change) source point =
      (fderivWithin ℝ (sequence index) target (change point)).comp
        (fderivWithin ℝ change source point) :=
    fderivWithin_comp point (hindex.differentiableOn_one _ (hmaps hpoint))
      (hchange.differentiableOn_one point hpoint) hmaps (hunique point hpoint)
  let first := fderivWithin ℝ limit target (change point)
  let second := fderivWithin ℝ (sequence index) target (change point)
  let derivative := fderivWithin ℝ change source point
  have hsplit : first.comp derivative - second.comp derivative = (first - second).comp derivative := by
    ext vector
    rfl
  have hsmall : ‖first - second‖ < epsilon / bound := by
    simpa only [first, second, dist_eq_norm] using hclose (change point) (hmaps hpoint)
  rw [hformulaLimit point hpoint, hformulaSequence, dist_eq_norm]
  change ‖first.comp derivative - second.comp derivative‖ < epsilon
  rw [hsplit]
  calc
    _ ≤ ‖first - second‖ * ‖derivative‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖first - second‖ * bound := mul_le_mul_of_nonneg_left (hbound point hpoint) (norm_nonneg _)
    _ < (epsilon / bound) * bound := mul_lt_mul_of_pos_right hsmall hboundPositive
    _ = epsilon := div_mul_cancel₀ _ hboundPositive.ne'

end

end JSPPenrose
