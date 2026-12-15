module

public import EllipticPdes.Sobolev.GraphLattice
public import EllipticPdes.Regularity.MollifyWkInfty
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bounded compactly supported weak tests for an L2 flux and an L1 source. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology Convolution RealInnerProductSpace ENNReal
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {dimension : ℕ}

theorem exists_bounded_smooth_weak_test_approximation
    {region : Set (EuclideanSpace ℝ (Fin dimension))} (hregion : IsOpen region)
    {value : EuclideanSpace ℝ (Fin dimension) → ℝ}
    {derivative : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension)}
    (hweak : HasWeakFDerivOn ⊤ value (fun point => innerSL ℝ (derivative point)) volume)
    (hvalue : MemLp value 2 volume) (hderivative : MemLp derivative 2 volume)
    (hcompact : HasCompactSupport value) (hsupport : tsupport value ⊆ region)
    (hmeasurable : Measurable value) (bound : ℝ)
    (hbound : ∀ᵐ point ∂volume, |value point| ≤ bound) :
    ∃ sequence : ℕ → testFunctions region,
      (∀ index point, |(sequence index : EuclideanSpace ℝ (Fin dimension) → ℝ) point| ≤ bound) ∧
      Tendsto (fun index => H1Graph.testGraphₗ volume region (sequence index)) atTop
        (𝓝 (H1Graph.mk
          ((hvalue.mono_measure Measure.restrict_le_self).toLp value)
          ((hderivative.mono_measure Measure.restrict_le_self).toLp derivative))) ∧
      ∀ᵐ point ∂volume, Tendsto (fun index => (sequence index : EuclideanSpace ℝ (Fin dimension) → ℝ) point) atTop (𝓝 (value point)) := by
  obtain ⟨radius, hradius, hthickening⟩ :=
    IsCompact.exists_cthickening_subset_open hcompact hregion hsupport
  let kernel : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin dimension)) := mollifier hradius
  let approximation := fun index =>
    (kernel index).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] value
  have hintegrable := H1Graph.integrable_of_memLp_hasCompactSupport hvalue hcompact
  have htest (index) : approximation index ∈ testFunctions region :=
    H1Graph.convolution_normed_mem_testFunctions hintegrable hcompact (kernel index)
      ((cthickening_mono (rOut_mollifier_le hradius index) _).trans hthickening)
  have happroximationBound (index point) : |approximation index point| ≤ bound := by
    dsimp only [approximation]
    rw [EllipticPdes.Embedding.convolution_lsmul_comm]
    exact
      abs_convolution_le_of_measurable (kernel index).nonneg_normed
        (kernel index).continuous_normed (kernel index).hasCompactSupport_normed
        (kernel index).integral_normed hmeasurable hbound point
  let weakDerivative := fun point => innerSL ℝ (derivative point)
  have hweakDerivative : MemLp weakDerivative 2 volume :=
    (innerSL ℝ : EuclideanSpace ℝ (Fin dimension) →L[ℝ]
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] ℝ).comp_memLp' hderivative
  have hfderiv (index point) : fderiv ℝ (approximation index) point =
      ((kernel index).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] weakDerivative) point := by
    have h := hasFDerivAt_convolution_of_forall_integral_eq (K := univ)
      (u := value) (G := weakDerivative)
      (by simpa using hintegrable.locallyIntegrable)
      (by simpa using hweakDerivative.locallyIntegrable one_le_two)
      (fun direction test htest htestCompact htestSupport =>
        (hweak direction).integral_eq htest htestCompact htestSupport)
      (kernel index) (y := point) (subset_univ _)
    simpa only [indicator_univ] using h.fderiv
  have hvalueConverges := tendsto_eLpNorm_normed_convolution_sub
    one_le_two ENNReal.ofNat_ne_top hvalue (tendsto_rOut_mollifier hradius)
  have hderivativeConverges := tendsto_eLpNorm_normed_convolution_sub
    one_le_two ENNReal.ofNat_ne_top hweakDerivative (tendsto_rOut_mollifier hradius)
  have hgraphConverges : Tendsto
      (fun index => H1Graph.testGraphₗ volume region ⟨approximation index, htest index⟩)
      atTop (𝓝 (H1Graph.mk
        ((hvalue.mono_measure Measure.restrict_le_self).toLp value)
        ((hderivative.mono_measure Measure.restrict_le_self).toLp derivative))) := by
    refine H1Graph.tendsto_mk_of_tendsto_eLpNorm
      (f := approximation) (g := fun index => gradient (approximation index)) _ _
      (fun index => H1Graph.coeFn_fnL_testGraphₗ ⟨_, htest index⟩)
      (fun index => H1Graph.coeFn_gradL_testGraphₗ ⟨_, htest index⟩) ?_ ?_
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        hvalueConverges (fun _ => zero_le) (fun index => ?_)
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        hderivativeConverges (fun _ => zero_le) (fun index => ?_)
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (eLpNorm_mono_ae
          (((continuous_gradient_of_mem (htest index)).aestronglyMeasurable).sub
            hderivative.aestronglyMeasurable) (Eventually.of_forall fun point => le_of_eq ?_))
      simp only [Pi.sub_apply, gradient, hfderiv]
      have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dimension))).symm
          (innerSL ℝ (derivative point)) = derivative point :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin dimension))).symm_apply_apply _
      conv_lhs => rw [← hdual]
      rw [← map_sub, LinearIsometryEquiv.norm_map]
  obtain ⟨indices, hindices, halmostEverywhere⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      hvalueConverges).exists_seq_tendsto_ae
  refine ⟨fun index => ⟨approximation (indices index), htest (indices index)⟩,
    fun index point => happroximationBound (indices index) point,
    hgraphConverges.comp hindices.tendsto_atTop, ?_⟩
  exact halmostEverywhere

theorem flux_identity_of_bounded_weak_test
    {region : Set (EuclideanSpace ℝ (Fin dimension))} (hregion : IsOpen region)
    (flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    {source : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hsource : Integrable source (volume.restrict region))
    (hequation : ∀ test : testFunctions region,
      (∫ point in region, inner ℝ (flux point) (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) =
        ∫ point in region, source point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)
    {value : EuclideanSpace ℝ (Fin dimension) → ℝ}
    {derivative : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension)}
    (hweak : HasWeakFDerivOn ⊤ value (fun point => innerSL ℝ (derivative point)) volume)
    (hvalue : MemLp value 2 volume) (hderivative : MemLp derivative 2 volume)
    (hcompact : HasCompactSupport value) (hsupport : tsupport value ⊆ region)
    (hmeasurable : Measurable value) (bound : ℝ)
    (hbound : ∀ᵐ point ∂volume, |value point| ≤ bound) :
    (∫ point in region, inner ℝ (flux point) (derivative point)) =
      ∫ point in region, source point * value point := by
  obtain ⟨sequence, hsequenceBound, hgraphConverges, hpointwise⟩ :=
    exists_bounded_smooth_weak_test_approximation hregion hweak hvalue hderivative
      hcompact hsupport hmeasurable bound hbound
  have hgradientConverges : Tendsto
      (fun index => H1Graph.gradL (H1Graph.testGraphₗ volume region (sequence index)))
      atTop (𝓝 ((hderivative.mono_measure Measure.restrict_le_self).toLp derivative)) :=
    (H1Graph.gradL (μ := volume) (Ω := region)).continuous.continuousAt.tendsto.comp hgraphConverges
  have hpairingConverges : Tendsto
      (fun index => inner ℝ flux (H1Graph.gradL (H1Graph.testGraphₗ volume region (sequence index))))
      atTop (𝓝 (inner ℝ flux ((hderivative.mono_measure Measure.restrict_le_self).toLp derivative))) :=
    (tendsto_const_nhds (x := flux)).inner hgradientConverges
  have hleft : Tendsto
      (fun index => ∫ point in region, inner ℝ (flux point)
        (gradient (sequence index : EuclideanSpace ℝ (Fin dimension) → ℝ) point))
      atTop (𝓝 (∫ point in region, inner ℝ (flux point) (derivative point))) := by
    have hsequenceIntegral (index) :
        inner ℝ flux (H1Graph.gradL (H1Graph.testGraphₗ volume region (sequence index))) =
          ∫ point in region, inner ℝ (flux point)
            (gradient (sequence index : EuclideanSpace ℝ (Fin dimension) → ℝ) point) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [H1Graph.coeFn_gradL_testGraphₗ (sequence index)] with point hpoint
      rw [hpoint]
    have hlimitIntegral : inner ℝ flux
        ((hderivative.mono_measure Measure.restrict_le_self).toLp derivative) =
          ∫ point in region, inner ℝ (flux point) (derivative point) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hderivative.mono_measure Measure.restrict_le_self).coeFn_toLp]
        with point hpoint
      rw [hpoint]
    simpa only [H1Graph.gradL_mk, hsequenceIntegral, hlimitIntegral] using hpairingConverges
  have hright : Tendsto
      (fun index => ∫ point in region, source point * (sequence index : EuclideanSpace ℝ (Fin dimension) → ℝ) point)
      atTop (𝓝 (∫ point in region, source point * value point)) := by
    apply tendsto_integral_of_dominated_convergence (fun point => bound * ‖source point‖)
    · intro index
      exact hsource.aestronglyMeasurable.mul
        ((sequence index).property.1.continuous.aestronglyMeasurable.mono_measure
          Measure.restrict_le_self)
    · exact hsource.norm.const_mul bound
    · intro index
      filter_upwards with point
      rw [norm_mul, Real.norm_eq_abs ((sequence index : EuclideanSpace ℝ (Fin dimension) → ℝ) point)]
      exact (mul_le_mul_of_nonneg_left (hsequenceBound index point) (norm_nonneg _)).trans_eq
        (mul_comm _ _)
    · filter_upwards [ae_restrict_of_ae hpointwise] with point hpoint
      exact hpoint.const_mul (source point)
  exact tendsto_nhds_unique hleft (hright.congr fun index => (hequation (sequence index)).symm)

end

end JSPPenrose
