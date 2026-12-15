module

public import JSPPenrose.ScalarInteriorH2
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Compact C1 convergence passes a divergence-form scalar equation to its
weak limit. The argument uses compact test support and genuine integrability.
It requires no convergence of second derivatives.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff

open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem tendsto_compact_integral_mul_of_uniform
    {compact : Set SpatialPoint} (hcompact : IsCompact compact)
    {sequence : ℕ → SpatialPoint → ℝ} {limit weight : SpatialPoint → ℝ}
    (hsequence : ∀ᶠ index in atTop, ContinuousOn (sequence index) compact)
    (hlimit : ContinuousOn limit compact) (hweight : ContinuousOn weight compact)
    (hconvergence : TendstoUniformlyOn sequence limit atTop compact) :
    Tendsto (fun index => ∫ point in compact, sequence index point * weight point)
      atTop (𝓝 (∫ point in compact, limit point * weight point)) := by
  let : IsFiniteMeasure (volume.restrict compact) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact hcompact.measure_lt_top⟩
  obtain ⟨limitBound, hlimitBound⟩ := hcompact.exists_bound_of_continuousOn hlimit
  obtain ⟨weightBound, hweightBound⟩ := hcompact.exists_bound_of_continuousOn hweight
  let B := max 0 limitBound
  let W := max 0 weightBound
  have hB : 0 ≤ B := le_max_left _ _
  have hW : 0 ≤ W := le_max_left _ _
  have hclose : ∀ᶠ index in atTop, ∀ point ∈ compact,
      dist (limit point) (sequence index point) < 1 :=
    Metric.tendstoUniformlyOn_iff.mp hconvergence 1 zero_lt_one
  apply tendsto_integral_filter_of_norm_le_const
  · filter_upwards [hsequence] with index hindex
    exact (hindex.mul hweight).aestronglyMeasurable hcompact.measurableSet
  · refine ⟨(B + 1) * W, ?_⟩
    filter_upwards [hclose] with index hindex
    filter_upwards [ae_restrict_mem hcompact.measurableSet] with point hpoint
    have hvalue : ‖sequence index point‖ ≤ B + 1 := by
      have htriangle := norm_sub_norm_le (sequence index point) (limit point)
      have hbound : ‖limit point‖ ≤ B :=
        (hlimitBound point hpoint).trans (le_max_right _ _)
      have hdistance := hindex point hpoint
      rw [dist_comm, dist_eq_norm] at hdistance
      linarith
    rw [norm_mul]
    exact mul_le_mul hvalue
      ((hweightBound point hpoint).trans (le_max_right _ _)) (norm_nonneg _) (by positivity)
  · filter_upwards [ae_restrict_mem hcompact.measurableSet] with point hpoint
    exact (hconvergence.tendsto_at hpoint).mul_const _

theorem localWeakSol_limit_of_C1_convergence
    {region : Set SpatialPoint} (hregion : IsOpen region)
    (coefficient : TensorField) (hcoefficient : ContinuousOn coefficient region)
    (sequence : ℕ → SpatialPoint → ℝ) (limit : SpatialPoint → ℝ)
    (sourceSequence : ℕ → SpatialPoint → ℝ) (source : SpatialPoint → ℝ)
    (hsequence : ∀ᶠ index in atTop, ContDiffOn ℝ 1 (sequence index) region)
    (hlimit : ContDiffOn ℝ 1 limit region)
    (hsourceSequence : ∀ᶠ index in atTop, ContinuousOn (sourceSequence index) region)
    (hsource : ContinuousOn source region)
    (hgradientConvergence : ∀ compact, IsCompact compact → compact ⊆ region →
      ∀ direction : SpatialIndex, TendstoUniformlyOn
        (fun index => partialD direction (sequence index)) (partialD direction limit) atTop compact)
    (hsourceConvergence : ∀ compact, IsCompact compact → compact ⊆ region →
      TendstoUniformlyOn sourceSequence source atTop compact)
    (hequation : ∀ᶠ index in atTop,
      LocalWeakSol region coefficient (fun _ _ => 0) (fun _ => 0)
        (sourceSequence index) (sequence index) (fun direction => partialD direction (sequence index))) :
    LocalWeakSol region coefficient (fun _ _ => 0) (fun _ => 0) source limit
      (fun direction => partialD direction limit) := by
  intro test htest hsupport hsubset
  let compact := tsupport test
  have hcompact : IsCompact compact := hsupport
  have htestDerivative (direction : SpatialIndex) : Continuous (partialD direction test) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpartialSequence (direction : SpatialIndex) :
      ∀ᶠ index in atTop, ContinuousOn (partialD direction (sequence index)) compact := by
    filter_upwards [hsequence] with index hindex
    exact ((hindex.continuousOn_fderiv_of_isOpen hregion le_rfl).clm_apply
      continuousOn_const).mono hsubset
  have hpartialLimit (direction : SpatialIndex) : ContinuousOn (partialD direction limit) compact :=
    ((hlimit.continuousOn_fderiv_of_isOpen hregion le_rfl).clm_apply
      continuousOn_const).mono hsubset
  have hweight (first second : SpatialIndex) : ContinuousOn
      (fun point => coefficient point first second * partialD second test point) compact :=
    (((tensorEntryMap first second).continuous.comp_continuousOn hcoefficient).mono hsubset).mul
      (htestDerivative second).continuousOn
  have htermLimit (first second : SpatialIndex) :
      Tendsto (fun index => ∫ point in compact,
        coefficient point first second * partialD first (sequence index) point * partialD second test point)
      atTop (𝓝 (∫ point in compact,
        coefficient point first second * partialD first limit point * partialD second test point)) := by
    simpa only [mul_left_comm, mul_comm, mul_assoc] using
      tendsto_compact_integral_mul_of_uniform hcompact (hpartialSequence first)
        (hpartialLimit first) (hweight first second)
        (hgradientConvergence compact hcompact hsubset first)
  have hsourceLimit : Tendsto
      (fun index => ∫ point in compact, sourceSequence index point * test point) atTop
      (𝓝 (∫ point in compact, source point * test point)) :=
    tendsto_compact_integral_mul_of_uniform hcompact
      (hsourceSequence.mono fun _ h => h.mono hsubset) (hsource.mono hsubset)
      htest.continuous.continuousOn (hsourceConvergence compact hcompact hsubset)
  have htestZero (point : SpatialPoint) (hpoint : point ∉ compact) : test point = 0 :=
    image_eq_zero_of_notMem_tsupport hpoint
  have hpartialZero (direction : SpatialIndex) (point : SpatialPoint) (hpoint : point ∉ compact) :
      partialD direction test point = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h => hpoint (tsupport_partialD_subset direction test h))
  have htermRestrict (function : SpatialPoint → ℝ) (first second : SpatialIndex) :
      (∫ point in region,
        coefficient point first second * partialD first function point * partialD second test point) =
      ∫ point in compact,
        coefficient point first second * partialD first function point * partialD second test point := by
    apply setIntegral_shrink_of_forall_eq_zero hsubset
    intro point hpoint
    rw [hpartialZero second point hpoint, mul_zero]
  have hsourceRestrict (function : SpatialPoint → ℝ) :
      (∫ point in region, function point * test point) =
        ∫ point in compact, function point * test point := by
    apply setIntegral_shrink_of_forall_eq_zero hsubset
    intro point hpoint
    rw [htestZero point hpoint, mul_zero]
  simp only [zero_mul, integral_zero, Finset.sum_const_zero, add_zero]
  simp_rw [htermRestrict, hsourceRestrict]
  have hsumLimit := tendsto_finsetSum Finset.univ (fun first _ =>
    tendsto_finsetSum Finset.univ (fun second _ => htermLimit first second))
  have hequal : ∀ᶠ index in atTop,
      (∑ first, ∑ second, ∫ point in compact,
        coefficient point first second * partialD first (sequence index) point * partialD second test point) =
      ∫ point in compact, sourceSequence index point * test point := by
    filter_upwards [hequation] with index hindex
    have h := hindex test htest hsupport hsubset
    simp only [zero_mul, integral_zero, Finset.sum_const_zero, add_zero] at h
    simpa only [htermRestrict, hsourceRestrict] using h
  exact tendsto_nhds_unique hsumLimit (hsourceLimit.congr' (hequal.mono fun _ h => h.symm))

end

end JSPPenrose
