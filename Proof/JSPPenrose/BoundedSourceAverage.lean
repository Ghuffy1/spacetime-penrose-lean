module

public import EllipticPdes.Regularity.DifferenceQuotient
public import EllipticPdes.Extension.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
The difference of a bounded scalar source is a divergence of a uniformly
bounded segment average. The identity is proved against smooth compact
tests, so the source needs no classical derivative.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity

def segmentSourceAverage {dimension : ℕ}
    (source : EuclideanSpace ℝ (Fin dimension) → ℝ) (direction : Fin dimension) (step : ℝ)
    (point : EuclideanSpace ℝ (Fin dimension)) : ℝ :=
  ∫ parameter in (0 : ℝ)..1, source (point + parameter • hshift direction step)

theorem segmentSourceAverage_measurable {dimension : ℕ}
    {source : EuclideanSpace ℝ (Fin dimension) → ℝ} (hsource : Measurable source)
    (direction : Fin dimension) (step : ℝ) : Measurable (segmentSourceAverage source direction step) := by
  have hproduct : StronglyMeasurable (fun pair : EuclideanSpace ℝ (Fin dimension) × ℝ =>
      source (pair.1 + pair.2 • hshift direction step)) :=
    (hsource.comp (by fun_prop)).stronglyMeasurable
  have hformula : segmentSourceAverage source direction step =
      (fun point => ∫ parameter in Ioc (0 : ℝ) 1,
        source (point + parameter • hshift direction step)) := by
    funext point
    exact intervalIntegral.integral_of_le zero_le_one
  rw [hformula]
  exact (hproduct.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable

theorem segmentSourceAverage_abs_le {dimension : ℕ}
    {source : EuclideanSpace ℝ (Fin dimension) → ℝ} {bound : ℝ}
    (hbound : ∀ point, |source point| ≤ bound) (direction : Fin dimension) (step : ℝ)
    (point : EuclideanSpace ℝ (Fin dimension)) :
    |segmentSourceAverage source direction step point| ≤ bound := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := bound)
    (f := fun parameter => source (point + parameter • hshift direction step))
    (fun parameter _ => by simpa only [Real.norm_eq_abs] using hbound _)
  simpa only [segmentSourceAverage, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h

theorem segmentSourceAverage_memLp {dimension : ℕ}
    {source : EuclideanSpace ℝ (Fin dimension) → ℝ} (hsource : Measurable source)
    {bound : ℝ} (hbound : ∀ point, |source point| ≤ bound)
    (direction : Fin dimension) (step : ℝ)
    (region : Set (EuclideanSpace ℝ (Fin dimension)))
    [IsFiniteMeasure (volume.restrict region)] (exponent : ℝ≥0∞) :
    MemLp (segmentSourceAverage source direction step) exponent (volume.restrict region) := by
  apply MemLp.of_bound (segmentSourceAverage_measurable hsource direction step).aestronglyMeasurable bound
  exact Eventually.of_forall fun point => by
    simpa only [Real.norm_eq_abs] using segmentSourceAverage_abs_le hbound direction step point

private theorem integrable_bounded_shift_test {dimension : ℕ}
    {source : EuclideanSpace ℝ (Fin dimension) → ℝ} (hsource : Measurable source)
    {bound : ℝ} (hbound : ∀ point, |source point| ≤ bound)
    {test : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (htest : Continuous test) (hsupport : HasCompactSupport test)
    (shift : EuclideanSpace ℝ (Fin dimension)) :
    Integrable (fun pair : EuclideanSpace ℝ (Fin dimension) × ℝ =>
      source (pair.1 + pair.2 • shift) * test pair.1)
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  let dominating : EuclideanSpace ℝ (Fin dimension) → ℝ := fun point => bound * ‖test point‖
  have hdominating : Integrable dominating volume :=
    (htest.norm.integrable_of_hasCompactSupport hsupport.norm).const_mul bound
  have hproduct := hdominating.comp_fst (volume.restrict (Ioc (0 : ℝ) 1))
  apply hproduct.mono'
    (((hsource.comp (by fun_prop)).mul (htest.measurable.comp measurable_fst)).aestronglyMeasurable)
  filter_upwards [] with pair
  change ‖source (pair.1 + pair.2 • shift) * test pair.1‖ ≤ bound * ‖test pair.1‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [Real.norm_eq_abs] using hbound (pair.1 + pair.2 • shift)) (norm_nonneg _)

private theorem translate_source_pairing {dimension : ℕ}
    (source test : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (shift : EuclideanSpace ℝ (Fin dimension)) :
    (∫ point, source (point + shift) * test point) =
      ∫ point, source point * test (point - shift) := by
  have h := (measurePreserving_add_right volume shift).integral_comp
    (measurableEmbedding_addRight shift) (fun point => source point * test (point - shift))
  simpa only [add_sub_cancel_right] using h

private theorem integrable_source_shifted_test {dimension : ℕ}
    {source : EuclideanSpace ℝ (Fin dimension) → ℝ} (hsource : Measurable source)
    {bound : ℝ} (hbound : ∀ point, |source point| ≤ bound)
    {test : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (htest : Continuous test) (hsupport : HasCompactSupport test)
    (shift : EuclideanSpace ℝ (Fin dimension)) :
    Integrable (fun pair : EuclideanSpace ℝ (Fin dimension) × ℝ =>
      source pair.1 * test (pair.1 - pair.2 • shift))
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  obtain ⟨testBound, htestBound⟩ := hsupport.exists_bound_of_continuous htest
  obtain ⟨radius, hradius⟩ := hsupport.isCompact.isBounded.subset_closedBall 0
  let spatialSet := closedBall (0 : EuclideanSpace ℝ (Fin dimension)) (radius + ‖shift‖)
  letI : IsFiniteMeasure (volume.restrict spatialSet) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let dominating := spatialSet.indicator (fun _ => bound * testBound)
  have hdominating : Integrable dominating volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (integrable_const _)
  have hproduct := hdominating.comp_fst (volume.restrict (Ioc (0 : ℝ) 1))
  have hparameter : ∀ᵐ pair ∂(volume : Measure (EuclideanSpace ℝ (Fin dimension))).prod
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)),
      pair.2 ∈ Ioc (0 : ℝ) 1 := by
    rw [ae_iff]
    have hset : {pair : EuclideanSpace ℝ (Fin dimension) × ℝ |
        pair.2 ∉ Ioc (0 : ℝ) 1} = Set.univ ×ˢ (Ioc (0 : ℝ) 1)ᶜ := by ext pair; simp
    rw [hset, Measure.prod_prod, Measure.restrict_apply' measurableSet_Ioc,
      compl_inter_self, measure_empty, mul_zero]
  refine hproduct.mono'
    (((hsource.comp measurable_fst).mul (htest.measurable.comp (by fun_prop))).aestronglyMeasurable) ?_
  filter_upwards [hparameter] with pair hpair
  by_cases hspatial : pair.1 ∈ spatialSet
  · rw [show dominating pair.1 = bound * testBound from Set.indicator_of_mem hspatial _]
    rw [norm_mul]
    exact mul_le_mul (by simpa only [Real.norm_eq_abs] using hbound pair.1) (htestBound _)
      (norm_nonneg _)
      ((abs_nonneg (source pair.1)).trans (hbound _))
  · have hzero : test (pair.1 - pair.2 • shift) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hsupportPoint
      have htestNorm : ‖pair.1 - pair.2 • shift‖ ≤ radius := by
        simpa only [mem_closedBall, dist_zero_right] using hradius hsupportPoint
      have hshiftNorm : ‖pair.2 • shift‖ ≤ ‖shift‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpair.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hpair.2
      have htriangle : ‖pair.1‖ ≤ ‖pair.1 - pair.2 • shift‖ + ‖pair.2 • shift‖ := by
        simpa only [sub_add_cancel] using norm_add_le (pair.1 - pair.2 • shift) (pair.2 • shift)
      apply hspatial
      change dist pair.1 0 ≤ radius + ‖shift‖
      rw [dist_zero_right]
      linarith
    rw [hzero, mul_zero, norm_zero,
      show dominating pair.1 = 0 from Set.indicator_of_notMem hspatial _]

theorem smooth_backward_difference_average {dimension : ℕ}
    {test : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (htest : ContDiff ℝ (⊤ : ℕ∞) test) (direction : Fin dimension)
    {step : ℝ} (hstep : step ≠ 0) (point : EuclideanSpace ℝ (Fin dimension)) :
    (test (point - hshift direction step) - test point) / step =
      -(∫ parameter in (0 : ℝ)..1,
        partialD direction test (point - parameter • hshift direction step)) := by
  let shift := hshift direction step
  have hpath (parameter : ℝ) : HasDerivAt
      (fun value : ℝ => test (point - value • shift))
      ((-step) * partialD direction test (point - parameter • shift)) parameter :=
    set_option backward.isDefEq.respectTransparency false in by
      have hline : HasDerivAt (fun value : ℝ => point - value • shift) (-shift) parameter := by
        simpa +instances only [one_smul, id_eq] using!
          ((hasDerivAt_id parameter).smul_const shift).const_sub point
      have hchain : HasDerivAt (fun value : ℝ => test (point - value • shift))
          (fderiv ℝ test (point - parameter • shift) (-shift)) parameter := by
        simpa +instances only [Function.comp_apply] using!
          (htest.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt parameter hline
      apply hchain.congr_deriv
      simp only [shift, hshift, map_neg, map_smul, smul_eq_mul, partialD, neg_mul]
  have hderivative : Continuous (fun parameter : ℝ =>
      (-step) * partialD direction test (point - parameter • shift)) :=
    continuous_const.mul ((htest.continuous_partialD (by simp) direction).comp (by fun_prop))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun parameter _ => hpath parameter)
    (hderivative.intervalIntegrable 0 1)
  have hFTC' : (-step) * (∫ parameter in (0 : ℝ)..1,
      partialD direction test (point - parameter • shift)) = test (point - shift) - test point := by
    simpa only [intervalIntegral.integral_const_mul, one_smul, zero_smul, sub_zero] using hFTC
  apply (div_eq_iff hstep).mpr
  dsimp only [shift] at hFTC'
  nlinarith only [hFTC']

theorem bounded_source_difference_divergence {dimension : ℕ}
    {source : EuclideanSpace ℝ (Fin dimension) → ℝ} (hsource : Measurable source)
    {bound : ℝ} (hbound : ∀ point, |source point| ≤ bound)
    {test : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (htest : ContDiff ℝ (⊤ : ℕ∞) test) (hsupport : HasCompactSupport test)
    (direction : Fin dimension) {step : ℝ} (hstep : step ≠ 0) :
    (∫ point, ((source (point + hshift direction step) - source point) / step) * test point) =
      -(∫ point, segmentSourceAverage source direction step point * partialD direction test point) := by
  let shift := hshift direction step
  have htestIntegral : Integrable (fun point => source point * test point) volume :=
    (htest.continuous.integrable_of_hasCompactSupport hsupport).bdd_mul
      hsource.aestronglyMeasurable (Eventually.of_forall fun point => by
        simpa only [Real.norm_eq_abs] using hbound point)
  have hshiftedTest : Integrable (fun point => source point * test (point - shift)) volume := by
    have htestShift : Continuous (fun point => test (point - shift)) :=
      htest.continuous.comp (continuous_id.sub continuous_const)
    have hsupportShift : HasCompactSupport (fun point => test (point - shift)) := by
      simpa only [Function.comp_def, Homeomorph.coe_addRight, sub_eq_add_neg] using
        hsupport.comp_homeomorph (Homeomorph.addRight (-shift))
    exact (htestShift.integrable_of_hasCompactSupport hsupportShift).bdd_mul
      hsource.aestronglyMeasurable (Eventually.of_forall fun point => by
        simpa only [Real.norm_eq_abs] using hbound point)
  have hsourceShift : Integrable (fun point => source (point + shift) * test point) volume :=
    (htest.continuous.integrable_of_hasCompactSupport hsupport).bdd_mul
      (hsource.comp (measurable_add_const shift)).aestronglyMeasurable
      (Eventually.of_forall fun point => by simpa only [Real.norm_eq_abs] using hbound (point + shift))
  have hfirst : (∫ point, ((source (point + shift) - source point) / step) * test point) =
      ∫ point, source point * ((test (point - shift) - test point) / step) := by
    calc
      _ = ((∫ point, source (point + shift) * test point) -
          ∫ point, source point * test point) / step := by
        rw [← integral_sub hsourceShift htestIntegral, ← integral_div]
        apply integral_congr_ae
        exact Eventually.of_forall fun point => by ring
      _ = _ := by
        rw [translate_source_pairing source test shift, ← integral_sub hshiftedTest htestIntegral,
          ← integral_div]
        apply integral_congr_ae
        exact Eventually.of_forall fun point => by ring
  have hpartial : Continuous (partialD direction test) := htest.continuous_partialD (by simp) direction
  have hpartialSupport : HasCompactSupport (partialD direction test) :=
    hsupport.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single direction 1)
  have hproductShift := integrable_source_shifted_test hsource hbound hpartial hpartialSupport shift
  have hproductDirect := integrable_bounded_shift_test hsource hbound hpartial hpartialSupport shift
  have hswapShift : (∫ point, source point * (∫ parameter in (0 : ℝ)..1,
      partialD direction test (point - parameter • shift))) =
      ∫ parameter in (0 : ℝ)..1, ∫ point, source point *
        partialD direction test (point - parameter • shift) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_integral_swap hproductShift]
    apply integral_congr_ae
    exact Eventually.of_forall fun point => (integral_const_mul _ _).symm
  have hswapDirect : (∫ point, (∫ parameter in (0 : ℝ)..1,
      source (point + parameter • shift)) * partialD direction test point) =
      ∫ parameter in (0 : ℝ)..1, ∫ point, source (point + parameter • shift) *
        partialD direction test point := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    rw [← integral_integral_swap hproductDirect]
    apply integral_congr_ae
    exact Eventually.of_forall fun point => (integral_mul_const _ _).symm
  rw [hfirst]
  have hFTC : (fun point => source point * ((test (point - shift) - test point) / step)) =
      fun point => -(source point * (∫ parameter in (0 : ℝ)..1,
        partialD direction test (point - parameter • shift))) := by
    funext point
    rw [smooth_backward_difference_average htest direction hstep point, mul_neg]
  rw [hFTC, integral_neg, hswapShift]
  have htranslation : (∫ parameter in (0 : ℝ)..1, ∫ point, source point *
      partialD direction test (point - parameter • shift)) =
      ∫ parameter in (0 : ℝ)..1, ∫ point, source (point + parameter • shift) *
        partialD direction test point := by
    apply intervalIntegral.integral_congr
    intro parameter _
    exact (translate_source_pairing source (partialD direction test) (parameter • shift)).symm
  rw [htranslation]
  exact congrArg Neg.neg hswapDirect.symm

theorem bounded_source_representative
    {X : Type*} [MeasurableSpace X] {measure : Measure X}
    {source : X → ℝ} (hsource : Measurable source) {bound : ℝ} (hbound : 0 ≤ bound)
    (hsourceBound : ∀ᵐ point ∂measure, |source point| ≤ bound) :
    ∃ representative : X → ℝ, Measurable representative ∧
      (∀ point, |representative point| ≤ bound) ∧ representative =ᵐ[measure] source := by
  let representative := fun point => max (-bound) (min bound (source point))
  refine ⟨representative, measurable_const.max (measurable_const.min hsource), ?_, ?_⟩
  · intro point
    apply abs_le.mpr
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  · filter_upwards [hsourceBound] with point hpoint
    have hbounds := abs_le.mp hpoint
    dsimp only [representative]
    rw [min_eq_right hbounds.2, max_eq_right hbounds.1]

end

end JSPPenrose
