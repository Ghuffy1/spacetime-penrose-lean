module

public import EllipticPdes.Embedding.WeakDerivChain
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! A bounded-derivative chain rule for a scalar function of a vector-valued weak graph. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JSPPenrose.VectorWeakChain

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology Convolution NNReal ENNReal ContDiff
open EllipticPdes EllipticPdes.Embedding

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {measure : Measure E} [measure.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [measure.IsAddHaarMeasure] in
private theorem integrable_pair_test {A : E → F →L[ℝ] ℝ} {g : E → F} {test : E → ℝ}
    (hA : AEStronglyMeasurable A measure) (hg : Integrable g measure)
    (htest : AEStronglyMeasurable test measure) {bound testBound : ℝ}
    (hbound : ∀ point, ‖A point‖ ≤ bound) (htestBound : ∀ point, ‖test point‖ ≤ testBound) :
    Integrable (fun point => A point (g point) * test point) measure := by
  have happly : AEStronglyMeasurable (fun point => A point (g point)) measure :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hA.prodMk hg.1)
  refine Integrable.mono' (hg.norm.const_mul (bound * testBound)) (happly.mul htest) ?_
  filter_upwards with point
  have hboundNonnegative := (norm_nonneg _).trans (hbound point)
  have htestNonnegative := (norm_nonneg _).trans (htestBound point)
  rw [norm_mul]
  calc
    _ ≤ (‖A point‖ * ‖g point‖) * ‖test point‖ :=
      mul_le_mul_of_nonneg_right ((A point).le_opNorm _) (norm_nonneg _)
    _ ≤ (bound * ‖g point‖) * testBound := by
      gcongr
      · exact hbound point
      · exact htestBound point
    _ = _ := by ring

private theorem integrable_composed_test {u : E → F} {test : E → ℝ} (hu : Integrable u measure)
    {function : F → ℝ} {bound : ℝ≥0} (hfunction : LipschitzWith bound function)
    (htest : Continuous test) (hcompact : HasCompactSupport test) :
    Integrable (fun point => function (u point) * test point) measure := by
  obtain ⟨testBound, htestBound⟩ := hcompact.exists_bound_of_continuous htest
  have hproduct := hu.norm.bdd_mul htest.norm.aestronglyMeasurable
    (Eventually.of_forall fun point => by simpa only [norm_norm] using htestBound point)
  refine Integrable.mono'
    ((hproduct.const_mul (bound : ℝ)).add
      ((htest.norm.integrable_of_hasCompactSupport hcompact.norm).const_mul |function 0|))
    ((hfunction.continuous.comp_aestronglyMeasurable hu.1).mul htest.aestronglyMeasurable) ?_
  filter_upwards with point
  have hnorm : |function (u point)| ≤ (bound : ℝ) * ‖u point‖ + |function 0| := by
    have h := hfunction.norm_sub_le (u point) 0
    simp only [sub_zero] at h
    calc
      _ ≤ |function 0| + |function (u point) - function 0| :=
        by simpa only [Real.norm_eq_abs] using
          norm_le_norm_add_norm_sub' (function (u point)) (function 0)
      _ ≤ |function 0| + (bound : ℝ) * ‖u point‖ := add_le_add le_rfl h
      _ = _ := by ring
  simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs]
  calc
    _ ≤ ((bound : ℝ) * ‖u point‖ + |function 0|) * |test point| :=
      mul_le_mul_of_nonneg_right hnorm (abs_nonneg _)
    _ = _ := by ring

private theorem composition_integral_tendsto {function : F → ℝ} {bound : ℝ≥0}
    (hfunction : LipschitzWith bound function) {test : E → ℝ} (htest : Continuous test)
    (hcompact : HasCompactSupport test) {u : ℕ → E → F} {limit : E → F}
    (hu : ∀ index, Integrable (u index) measure) (hlimit : Integrable limit measure)
    (hconverges : Tendsto (fun index => eLpNorm (u index - limit) 1 measure) atTop (𝓝 0)) :
    Tendsto (fun index => ∫ point, function (u index point) * test point ∂measure) atTop
      (𝓝 (∫ point, function (limit point) * test point ∂measure)) := by
  obtain ⟨testBound, htestBound⟩ := hcompact.exists_bound_of_continuous htest
  rw [← tendsto_sub_nhds_zero_iff]
  have hzero : Tendsto
      (fun index => (bound : ℝ) * testBound * (eLpNorm (u index - limit) 1 measure).toReal) atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconverges).const_mul
      ((bound : ℝ) * testBound)
  refine squeeze_zero_norm (fun index => ?_) hzero
  rw [← integral_sub (integrable_composed_test (hu index) hfunction htest hcompact)
    (integrable_composed_test hlimit hfunction htest hcompact)]
  have hdom := ((hu index).sub hlimit).norm.const_mul ((bound : ℝ) * testBound)
  refine (norm_integral_le_of_norm_le hdom (Eventually.of_forall fun point => ?_)).trans_eq ?_
  · rw [← sub_mul, norm_mul]
    calc
      _ ≤ ((bound : ℝ) * ‖u index point - limit point‖) * testBound :=
        mul_le_mul (hfunction.norm_sub_le _ _) (htestBound point) (norm_nonneg _) (by positivity)
      _ = _ := by simp only [Pi.sub_apply]; ring
  · rw [integral_const_mul,
      integral_norm_eq_lintegral_enorm ((hu index).sub hlimit).aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_enorm ((hu index).sub hlimit).aestronglyMeasurable]

private theorem derivative_integral_tendsto
    {coefficient : F → F →L[ℝ] ℝ} (hcoefficient : Continuous coefficient) {bound : ℝ≥0}
    (hbound : ∀ vector, ‖coefficient vector‖ ≤ bound)
    {test : E → ℝ} (htest : AEStronglyMeasurable test measure)
    {testBound : ℝ} (htestBound : ∀ point, ‖test point‖ ≤ testBound)
    {u : ℕ → E → F} {limit : E → F} (hu : ∀ index, AEStronglyMeasurable (u index) measure)
    {g : ℕ → E → F} {derivative : E → F}
    (hg : ∀ index, Integrable (g index) measure) (hderivative : Integrable derivative measure)
    (hconverges : Tendsto (fun index => eLpNorm (g index - derivative) 1 measure) atTop (𝓝 0))
    (hae : ∀ᵐ point ∂measure, Tendsto (fun index => u index point) atTop (𝓝 (limit point))) :
    Tendsto (fun index => ∫ point, coefficient (u index point) (g index point) * test point ∂measure)
      atTop (𝓝 (∫ point, coefficient (limit point) (derivative point) * test point ∂measure)) := by
  have hA (index) := integrable_pair_test (hcoefficient.comp_aestronglyMeasurable (hu index))
    ((hg index).sub hderivative) htest (fun point => hbound _) htestBound
  have hB (index) := integrable_pair_test (hcoefficient.comp_aestronglyMeasurable (hu index))
    hderivative htest (fun point => hbound _) htestBound
  have hsplit (index) :
      (∫ point, coefficient (u index point) (g index point) * test point ∂measure) =
      (∫ point, coefficient (u index point) (g index point - derivative point) * test point ∂measure) +
        ∫ point, coefficient (u index point) (derivative point) * test point ∂measure := by
    simp_rw [← Pi.sub_apply (g index) derivative]
    rw [← integral_add (hA index) (hB index)]
    apply integral_congr_ae
    exact Eventually.of_forall fun point => by
      simp only [Pi.sub_apply]
      rw [map_sub]
      ring
  have hfirst : Tendsto
      (fun index => ∫ point, coefficient (u index point) (g index point - derivative point) * test point ∂measure)
      atTop (𝓝 0) := by
    have hzero : Tendsto
        (fun index => (bound : ℝ) * testBound * (eLpNorm (g index - derivative) 1 measure).toReal)
        atTop (𝓝 0) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconverges).const_mul
        ((bound : ℝ) * testBound)
    refine squeeze_zero_norm (fun index => ?_) hzero
    refine (norm_integral_le_of_norm_le
      (((hg index).sub hderivative).norm.const_mul ((bound : ℝ) * testBound))
        (Eventually.of_forall fun point => ?_)).trans_eq ?_
    · rw [norm_mul]
      calc
        _ ≤ ((bound : ℝ) * ‖g index point - derivative point‖) * testBound :=
          mul_le_mul (((coefficient (u index point)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _))) (htestBound point)
            (norm_nonneg _) (by positivity)
        _ = _ := by simp only [Pi.sub_apply]; ring
    · rw [integral_const_mul,
        integral_norm_eq_lintegral_enorm ((hg index).sub hderivative).aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_enorm ((hg index).sub hderivative).aestronglyMeasurable]
  have hsecond : Tendsto
      (fun index => ∫ point, coefficient (u index point) (derivative point) * test point ∂measure)
      atTop (𝓝 (∫ point, coefficient (limit point) (derivative point) * test point ∂measure)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun point => (bound : ℝ) * testBound * ‖derivative point‖)
      (fun index => (hB index).1) (hderivative.norm.const_mul _) (fun index => ?_) ?_
    · exact Eventually.of_forall fun point => by
        rw [norm_mul]
        calc
          _ ≤ ((bound : ℝ) * ‖derivative point‖) * testBound :=
            mul_le_mul (((coefficient (u index point)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _))) (htestBound point)
              (norm_nonneg _) (by positivity)
          _ = _ := by ring
    · filter_upwards [hae] with point hpoint
      exact (((ContinuousLinearMap.apply ℝ ℝ (derivative point)).continuous.tendsto _).comp
        ((hcoefficient.tendsto _).comp hpoint)).mul_const (test point)
  simpa only [hsplit, zero_add] using hfirst.add hsecond

theorem comp_of_bounded_derivative {region : Opens E} {u : E → F} {G : E → E →L[ℝ] F}
    (hweak : HasWeakFDerivOn region u G measure) (function : F → ℝ)
    (hfunction : ContDiff ℝ 1 function) (bound : ℝ≥0)
    (hbound : ∀ vector, ‖fderiv ℝ function vector‖ ≤ bound) :
    HasWeakFDerivOn region (fun point => function (u point))
      (fun point => (fderiv ℝ function (u point)).comp (G point)) measure := by
  have hlipschitz : LipschitzWith bound function :=
    lipschitzWith_of_nnNorm_fderiv_le (hfunction.differentiable one_ne_zero)
      (fun vector => by exact_mod_cast hbound vector)
  have hderivativeContinuous : Continuous (fderiv ℝ function) := hfunction.continuous_fderiv one_ne_zero
  have hu := (hweak 0).locallyIntegrableOn_fun
  have hG := hweak.locallyIntegrableOn
  have hcomposed : LocallyIntegrableOn (fun point => function (u point)) region measure := by
    apply (locallyIntegrableOn_iff region.isOpen.isLocallyClosed).mpr
    intro compact hsubset hcompact
    letI : IsFiniteMeasure (measure.restrict compact) := ⟨by simpa using hcompact.measure_lt_top⟩
    have huCompact := hu.integrableOn_compact_subset hsubset hcompact
    refine Integrable.mono' ((huCompact.norm.const_mul (bound : ℝ)).add
      (integrable_const |function 0|))
      (hfunction.continuous.comp_aestronglyMeasurable huCompact.1) ?_
    filter_upwards with point
    have h := hlipschitz.norm_sub_le (u point) 0
    simp only [sub_zero] at h
    have htriangle := norm_le_norm_add_norm_sub' (function (u point)) (function 0)
    simp only [Pi.add_apply, Real.norm_eq_abs] at h htriangle ⊢
    linarith
  intro direction
  have hGdirection := (hweak direction).locallyIntegrableOn
  have hpair : LocallyIntegrableOn
      (fun point => fderiv ℝ function (u point) (G point direction)) region measure := by
    apply (locallyIntegrableOn_iff region.isOpen.isLocallyClosed).mpr
    intro compact hsubset hcompact
    have huCompact := hu.integrableOn_compact_subset hsubset hcompact
    have hGcompact := hGdirection.integrableOn_compact_subset hsubset hcompact
    simp only [IntegrableOn]
    simpa only [mul_one] using integrable_pair_test (test := fun _ : E => (1 : ℝ)) (testBound := 1)
      (hderivativeContinuous.comp_aestronglyMeasurable huCompact.1) hGcompact
      aestronglyMeasurable_const (fun point => hbound _) (fun _ => by norm_num)
  refine hasWeakLineDerivOn_iff.mpr ⟨hcomposed, hpair, ?_⟩
  intro test htest htestCompact htestSubset
  obtain ⟨radius, hradius, hsubset⟩ := IsCompact.exists_cthickening_subset_open
    htestCompact region.isOpen htestSubset
  let compact := cthickening radius (tsupport test)
  have hcompact : IsCompact compact := htestCompact.cthickening
  have hmeasurable : MeasurableSet compact := hcompact.isClosed.measurableSet
  let raw := compact.indicator u
  let rawDerivative := compact.indicator (fun point => G point direction)
  have hraw : Integrable raw measure :=
    (hu.integrableOn_compact_subset hsubset hcompact).integrable_indicator hmeasurable
  have hrawDerivative : Integrable rawDerivative measure :=
    (hGdirection.integrableOn_compact_subset hsubset hcompact).integrable_indicator hmeasurable
  let approximation := fun index =>
    (mollifier hradius index : ContDiffBump (0 : E)).normed measure ⋆[ContinuousLinearMap.lsmul ℝ ℝ, measure] raw
  let derivativeApproximation := fun index =>
    (mollifier hradius index : ContDiffBump (0 : E)).normed measure ⋆[ContinuousLinearMap.lsmul ℝ ℝ, measure] rawDerivative
  have hsmooth (index) : ContDiff ℝ (⊤ : ℕ∞) (approximation index) :=
    contDiff_normed_convolution _ hraw.locallyIntegrable
  have happCompact (index) : HasCompactSupport (approximation index) :=
    hasCompactSupport_normed_convolution _ (hcompact.of_isClosed_subset isClosed_closure
      (closure_minimal support_indicator_subset hcompact.isClosed))
  have happIntegral (index) : Integrable (approximation index) measure :=
    (hsmooth index).continuous.integrable_of_hasCompactSupport (happCompact index)
  have hderivativeIntegral (index) : Integrable (derivativeApproximation index) measure :=
    (contDiff_normed_convolution _ hrawDerivative.locallyIntegrable).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_normed_convolution _ (hcompact.of_isClosed_subset isClosed_closure
        (closure_minimal support_indicator_subset hcompact.isClosed)))
  have hconverges := tendsto_eLpNorm_normed_convolution_sub le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.mpr hraw) (tendsto_rOut_mollifier (E := E) hradius)
  have hderivativeConverges := tendsto_eLpNorm_normed_convolution_sub le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.mpr hrawDerivative) (tendsto_rOut_mollifier (E := E) hradius)
  obtain ⟨indices, hindices, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hconverges).exists_seq_tendsto_ae
  have hpartial (index point) :
      fderiv ℝ function (approximation index point)
        (fderiv ℝ (approximation index) point direction) * test point =
      fderiv ℝ function (approximation index point) (derivativeApproximation index point) * test point := by
    by_cases hpoint : point ∈ tsupport test
    · have hball : closedBall point (mollifier hradius index : ContDiffBump (0 : E)).rOut ⊆ compact :=
        (closedBall_subset_closedBall (rOut_mollifier_le hradius index)).trans
          (closedBall_subset_cthickening hpoint radius)
      have hdiff := hweak.hasFDerivAt_convolution hmeasurable hsubset
        (hu.integrableOn_compact_subset hsubset hcompact)
        (hG.integrableOn_compact_subset hsubset hcompact) (mollifier hradius index) hball
      have hderivative : fderiv ℝ (approximation index) point direction =
          derivativeApproximation index point := by
        rw [hdiff.fderiv]
        have hex := (mollifier hradius index : ContDiffBump (0 : E)).hasCompactSupport_normed.convolutionExists_left
          (L := ContinuousLinearMap.lsmul ℝ ℝ) ((mollifier hradius index).continuous_normed (μ := measure))
          ((hG.integrableOn_compact_subset hsubset hcompact).integrable_indicator hmeasurable).locallyIntegrable point
        change ((mollifier hradius index : ContDiffBump (0 : E)).normed measure
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, measure] compact.indicator G) point direction =
          ((mollifier hradius index : ContDiffBump (0 : E)).normed measure
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, measure]
              compact.indicator (fun other => G other direction)) point
        rw [convolution_def, convolution_def, ContinuousLinearMap.integral_apply hex]
        apply integral_congr_ae
        exact Eventually.of_forall fun other => by
          by_cases hother : point - other ∈ compact
          · have hc : point - other ∈ cthickening radius (tsupport test) := hother
            simp [compact, hc, ContinuousLinearMap.lsmul_apply]
          · have hc : point - other ∉ cthickening radius (tsupport test) := hother
            simp [compact, hc, ContinuousLinearMap.lsmul_apply]
      rw [hderivative]
    · rw [image_eq_zero_of_notMem_tsupport hpoint, mul_zero, mul_zero]
  have hclassical (index) :
      (∫ point, function (approximation index point) * fderiv ℝ test point direction ∂measure) =
      -∫ point, fderiv ℝ function (approximation index point) (derivativeApproximation index point) * test point ∂measure := by
    have hcomposite := hfunction.comp ((hsmooth index).of_le (by simp))
    have hderiv : ∀ point, fderiv ℝ (function ∘ approximation index) point direction =
        fderiv ℝ function (approximation index point) (fderiv ℝ (approximation index) point direction) := by
      intro point
      exact congrArg (fun linear : E →L[ℝ] ℝ => linear direction)
        (fderiv_comp point (hfunction.differentiable one_ne_zero _)
          ((hsmooth index).differentiable (by simp) _))
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((hcomposite.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul htest.continuous
        |>.integrable_of_hasCompactSupport htestCompact.mul_left)
      (integrable_composed_test (happIntegral index) hlipschitz
        ((htest.continuous_fderiv (by simp)).clm_apply continuous_const)
        (htestCompact.fderiv_apply (𝕜 := ℝ) direction))
      (integrable_composed_test (happIntegral index) hlipschitz htest.continuous htestCompact)
      (fun point _ => hcomposite.differentiable one_ne_zero point)
      (fun point _ => htest.differentiable (by simp) point)
    simpa only [Function.comp_apply, hderiv, hpartial] using h
  have hleft := (composition_integral_tendsto hlipschitz
    ((htest.continuous_fderiv (by simp)).clm_apply continuous_const)
    (htestCompact.fderiv_apply (𝕜 := ℝ) direction) happIntegral hraw hconverges).comp hindices.tendsto_atTop
  obtain ⟨testBound, htestBound⟩ := htestCompact.exists_bound_of_continuous htest.continuous
  have hright := (derivative_integral_tendsto hderivativeContinuous hbound htest.continuous.aestronglyMeasurable
    htestBound (fun index => (hsmooth (indices index)).continuous.aestronglyMeasurable)
    (fun index => hderivativeIntegral (indices index)) hrawDerivative
    (hderivativeConverges.comp hindices.tendsto_atTop) hae).neg
  have hlimit := tendsto_nhds_unique hleft (hright.congr fun index => (hclassical (indices index)).symm)
  change (∫ point, fderiv ℝ test point direction * function (u point) ∂measure) =
    -∫ point, test point * fderiv ℝ function (u point) (G point direction) ∂measure
  calc
    _ = ∫ point, function (raw point) * fderiv ℝ test point direction ∂measure := by
      apply integral_congr_ae
      exact Eventually.of_forall fun point => by
        by_cases hpoint : point ∈ compact
        · simp only [raw, indicator_of_mem hpoint, mul_comm]
        · have houtside : point ∉ tsupport test :=
            fun hmem => hpoint (self_subset_cthickening (tsupport test) hmem)
          have hzero : fderiv ℝ test point direction = 0 := by
            rw [fderiv_of_notMem_tsupport ℝ houtside, ContinuousLinearMap.zero_apply]
          simp only [hzero, mul_zero, zero_mul]
    _ = -∫ point, fderiv ℝ function (raw point) (rawDerivative point) * test point ∂measure := hlimit
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun point => by
        by_cases hpoint : point ∈ compact
        · simp only [raw, rawDerivative, indicator_of_mem hpoint, mul_comm]
        · have hzero : test point = 0 := image_eq_zero_of_notMem_tsupport
            (fun hmem => hpoint (self_subset_cthickening (tsupport test) hmem))
          simp only [hzero, mul_zero, zero_mul]

end

end JSPPenrose.VectorWeakChain
