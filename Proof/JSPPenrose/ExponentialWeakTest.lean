module

public import JSPPenrose.BoundedWeakTestApproximation
public import JSPPenrose.LocalVectorWeakChain
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Support

/-! The exponential test is admissible for a bounded W12 scalar and an L1 source. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology RealInnerProductSpace ENNReal
open EllipticPdes EllipticPdes.Sobolev

variable {dimension : ℕ}

theorem exponential_weak_test_identity
    {region : Set (EuclideanSpace ℝ (Fin dimension))} (hregion : IsOpen region)
    (flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    {source : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hsource : Integrable source (volume.restrict region))
    (hequation : ∀ test : testFunctions region,
      (∫ point in region, inner ℝ (flux point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) =
          ∫ point in region, source point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)
    (value : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (derivative : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension))
    (hweak : HasWeakFDerivOn ⟨region, hregion⟩ value
      (fun point => innerSL ℝ (derivative point)) volume)
    (hvalue : Measurable value) (hderivative : MemLp derivative 2 (volume.restrict region))
    (bound : ℝ) (hbound : 0 ≤ bound) (hbounded : ∀ point ∈ region, |value point| ≤ bound)
    (rate : ℝ) (test : testFunctions region) :
    (∫ point in region, inner ℝ (flux point)
      ((rate * Real.exp (rate * value point)) • gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point +
        (rate ^ 2 * Real.exp (rate * value point) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) • derivative point)) =
      ∫ point in region, source point * (rate * Real.exp (rate * value point) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) := by
  let function : ℝ → ℝ := fun realValue => rate * Real.exp (rate * realValue)
  have hfunction : ContDiff ℝ 1 function :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hfunctionDerivative (realValue : ℝ) : deriv function realValue =
      rate ^ 2 * Real.exp (rate * realValue) := by
    have h := ((((hasDerivAt_id realValue).const_mul rate).exp).const_mul rate)
    convert h.deriv using 1 <;> simp only [function, id_eq, mul_one] <;> ring
  have himage : ∀ point ∈ region, value point ∈ closedBall (0 : ℝ) bound := by
    intro point hpoint
    simpa only [mem_closedBall, Real.dist_eq, sub_zero] using hbounded point hpoint
  have hcomposition := VectorWeakChain.comp_of_compact_image hweak ⊤ function
    hfunction.contDiffOn (closedBall (0 : ℝ) bound) (isCompact_closedBall _ _)
    (subset_univ _) himage
  have hcomposed : HasWeakFDerivOn ⟨region, hregion⟩
      (fun point => function (value point))
      (fun point => (rate ^ 2 * Real.exp (rate * value point)) • innerSL ℝ (derivative point)) volume := by
    apply hcomposition.congr_ae EventuallyEq.rfl
    filter_upwards with point
    ext direction
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      fderiv_eq_deriv_mul, hfunctionDerivative, smul_eq_mul]
  let testValue := fun point => function (value point) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point
  let testDerivative := fun point =>
    function (value point) • gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point +
      (rate ^ 2 * Real.exp (rate * value point) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) • derivative point
  have hproduct : HasWeakFDerivOn ⟨region, hregion⟩ testValue
      (fun point => innerSL ℝ (testDerivative point)) volume := by
    have h := hcomposed.smul_left test.property.1
    apply h.congr_ae
    · filter_upwards with point
      simp only [testValue, smul_eq_mul, mul_comm]
    · filter_upwards with point
      ext direction
      simp only [testDerivative, map_add, map_smul, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, inner_add_left, real_inner_smul_left,
        _root_.inner_gradient_left, smul_eq_mul]
      ring
  have hsupportValue : tsupport testValue ⊆ tsupport (test : EuclideanSpace ℝ (Fin dimension) → ℝ) :=
    tsupport_mul_subset_right
  have hproductGlobal : HasWeakFDerivOn ⊤ testValue
      (fun point => innerSL ℝ (testDerivative point)) volume := by
    apply hproduct.top_of_forall_notMem_eq_zero test.property.2.1 test.property.2.2
    · intro point hpoint
      simp only [testValue, image_eq_zero_of_notMem_tsupport hpoint, mul_zero]
    · intro point hpoint
      have htestZero := image_eq_zero_of_notMem_tsupport hpoint
      have hgradientZero : gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point = 0 := by
        simp only [gradient, fderiv_of_notMem_tsupport ℝ hpoint, map_zero]
      simp only [testDerivative, htestZero, hgradientZero, mul_zero, zero_smul, smul_zero,
        add_zero, map_zero]
  obtain ⟨functionBound, hfunctionBound⟩ :=
    (isCompact_closedBall (0 : ℝ) bound).exists_bound_of_continuousOn hfunction.continuous.continuousOn
  obtain ⟨derivativeBound, hderivativeBound⟩ :=
    (isCompact_closedBall (0 : ℝ) bound).exists_bound_of_continuousOn
      (hfunction.continuous_deriv_one.continuousOn)
  obtain ⟨testBound, htestBound⟩ := test.property.2.1.exists_bound_of_continuous test.property.1.continuous
  have htestBoundNonnegative : 0 ≤ testBound :=
    (norm_nonneg _).trans (htestBound 0)
  let actualFunctionBound := max functionBound 0
  let actualDerivativeBound := max derivativeBound 0
  have hfunctionBounded (point) (hpoint : point ∈ region) :
      ‖function (value point)‖ ≤ actualFunctionBound :=
    (hfunctionBound _ (himage point hpoint)).trans (le_max_left _ _)
  have hderivativeBounded (point) (hpoint : point ∈ region) :
      ‖rate ^ 2 * Real.exp (rate * value point)‖ ≤ actualDerivativeBound := by
    rw [← hfunctionDerivative]
    exact (hderivativeBound _ (himage point hpoint)).trans (le_max_left _ _)
  have htestValueMeasurable : Measurable testValue :=
    (hfunction.continuous.measurable.comp hvalue).mul test.property.1.continuous.measurable
  have htestValueBound : ∀ point, |testValue point| ≤ actualFunctionBound * testBound := by
    intro point
    by_cases hpoint : point ∈ tsupport (test : EuclideanSpace ℝ (Fin dimension) → ℝ)
    · change |function (value point) * _| ≤ _
      rw [← Real.norm_eq_abs, norm_mul]
      exact mul_le_mul (hfunctionBounded point (test.property.2.2 hpoint))
        (htestBound point) (norm_nonneg _) (le_max_right _ _)
    · simp only [testValue, image_eq_zero_of_notMem_tsupport hpoint, mul_zero, abs_zero]
      exact mul_nonneg (le_max_right _ _) htestBoundNonnegative
  have htestValueMem : MemLp testValue 2 volume := by
    apply ((test.property.1.continuous).memLp_of_hasCompactSupport test.property.2.1).of_le_mul
      (c := actualFunctionBound) htestValueMeasurable.aestronglyMeasurable
    filter_upwards with point
    by_cases hpoint : point ∈ tsupport (test : EuclideanSpace ℝ (Fin dimension) → ℝ)
    · simpa only [testValue, norm_mul] using
        mul_le_mul_of_nonneg_right (hfunctionBounded point (test.property.2.2 hpoint)) (norm_nonneg _)
    · simp only [testValue, image_eq_zero_of_notMem_tsupport hpoint, mul_zero, norm_zero, le_refl]
  have hderivativeLocalized : MemLp
      ((tsupport (test : EuclideanSpace ℝ (Fin dimension) → ℝ)).indicator derivative) 2 volume := by
    apply (memLp_indicator_iff_restrict (isClosed_tsupport _).measurableSet.nullMeasurableSet).mpr
    exact hderivative.mono_measure (Measure.restrict_mono test.property.2.2 le_rfl)
  have hgradientMem : MemLp
      (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ)) 2 volume :=
    (continuous_gradient_of_mem test.property).memLp_of_hasCompactSupport
      (hasCompactSupport_gradient_of_mem test.property)
  have htestDerivativeMem : MemLp testDerivative 2 volume := by
    have hfirst : MemLp
        (fun point => function (value point) • gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)
        2 volume := by
      apply hgradientMem.of_le_mul (c := actualFunctionBound)
        ((hfunction.continuous.measurable.comp hvalue).aestronglyMeasurable.smul
          hgradientMem.aestronglyMeasurable)
      filter_upwards with point
      change ‖function (value point) • gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point‖ ≤ _
      by_cases hpoint : point ∈ tsupport (test : EuclideanSpace ℝ (Fin dimension) → ℝ)
      · simp only [Pi.smul_apply,Function.comp_apply,norm_smul]
        exact mul_le_mul_of_nonneg_right (hfunctionBounded point (test.property.2.2 hpoint)) (norm_nonneg _)
      · have hzero : gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point = 0 := by
          simp only [gradient, fderiv_of_notMem_tsupport ℝ hpoint, map_zero]
        simp only [Pi.smul_apply,Function.comp_apply,hzero, smul_zero, norm_zero, mul_zero,le_refl]
    have hsecond : MemLp
        (fun point => (rate ^ 2 * Real.exp (rate * value point) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) • derivative point)
        2 volume := by
      have hcoefficient : Measurable
          (fun point => rate ^ 2 * Real.exp (rate * value point) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) :=
        (measurable_const.mul (Real.continuous_exp.measurable.comp
          (measurable_const.mul hvalue))).mul test.property.1.continuous.measurable
      have hequal :
          (fun point => (rate ^ 2 * Real.exp (rate * value point) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) • derivative point) =
          (fun point => (rate ^ 2 * Real.exp (rate * value point) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) •
            (tsupport (test : EuclideanSpace ℝ (Fin dimension) → ℝ)).indicator derivative point) := by
        funext point
        by_cases hpoint : point ∈ tsupport (test : EuclideanSpace ℝ (Fin dimension) → ℝ)
        · rw [indicator_of_mem hpoint]
        · simp only [image_eq_zero_of_notMem_tsupport hpoint, mul_zero, zero_smul]
      rw [hequal]
      apply hderivativeLocalized.of_le_mul (c := actualDerivativeBound * testBound)
        (hcoefficient.aestronglyMeasurable.smul hderivativeLocalized.aestronglyMeasurable)
      filter_upwards with point
      change ‖(rate ^ 2 * Real.exp (rate * value point) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) • ((tsupport (test : _ → ℝ)).indicator derivative point)‖ ≤ _
      by_cases hpoint : point ∈ tsupport (test : EuclideanSpace ℝ (Fin dimension) → ℝ)
      · simp only [Pi.smul_apply, indicator_of_mem hpoint, norm_smul, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (by simpa only [norm_mul] using hderivativeBounded point (test.property.2.2 hpoint))
            (htestBound point) (norm_nonneg _) (le_max_right _ _)) (norm_nonneg _)
      · simp only [Pi.smul_apply, indicator_of_notMem hpoint, image_eq_zero_of_notMem_tsupport hpoint,
          mul_zero, zero_smul, smul_zero, norm_zero,le_refl]
    exact hfirst.add hsecond
  simpa only [testValue, testDerivative, function] using flux_identity_of_bounded_weak_test hregion
    flux hsource hequation hproductGlobal htestValueMem htestDerivativeMem
    (test.property.2.1.of_isClosed_subset (isClosed_tsupport _) hsupportValue)
    (hsupportValue.trans test.property.2.2) htestValueMeasurable (actualFunctionBound * testBound)
    (Eventually.of_forall htestValueBound)

theorem exponential_weak_test_identity_of_ae_bound
    {region : Set (EuclideanSpace ℝ (Fin dimension))} (hregion : IsOpen region)
    (flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    {source : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hsource : Integrable source (volume.restrict region))
    (hequation : ∀ test : testFunctions region,
      (∫ point in region, inner ℝ (flux point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) =
          ∫ point in region, source point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)
    (value : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (derivative : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension))
    (hweak : HasWeakFDerivOn ⟨region, hregion⟩ value
      (fun point => innerSL ℝ (derivative point)) volume)
    (hvalue : Measurable value) (hderivative : MemLp derivative 2 (volume.restrict region))
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hbounded : ∀ᵐ point ∂volume.restrict region, |value point| ≤ bound)
    (rate : ℝ) (test : testFunctions region) :
    (∫ point in region, inner ℝ (flux point)
      ((rate * Real.exp (rate * value point)) • gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point +
        (rate ^ 2 * Real.exp (rate * value point) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) • derivative point)) =
      ∫ point in region, source point * (rate * Real.exp (rate * value point) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) := by
  let boundedValue := fun point => max (-bound) (min bound (value point))
  have hequal : value =ᵐ[volume.restrict region] boundedValue := by
    filter_upwards [hbounded] with point hpoint
    obtain ⟨hlower, hupper⟩ := abs_le.mp hpoint
    simp only [boundedValue, min_eq_right hupper, max_eq_right hlower]
  have hboundedValue : ∀ point ∈ region, |boundedValue point| ≤ bound := by
    intro point _
    apply abs_le.mpr
    constructor
    · exact le_max_left _ _
    · exact max_le ((neg_nonpos.mpr hbound).trans hbound) (min_le_left _ _)
  have hboundedMeasurable : Measurable boundedValue :=
    measurable_const.max (measurable_const.min hvalue)
  have hresult := exponential_weak_test_identity hregion flux hsource hequation
    boundedValue derivative (hweak.congr_ae hequal EventuallyEq.rfl)
    hboundedMeasurable hderivative bound hbound hboundedValue rate test
  calc
    _ = ∫ point in region, inner ℝ (flux point)
        ((rate * Real.exp (rate * boundedValue point)) •
          gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point +
          (rate ^ 2 * Real.exp (rate * boundedValue point) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) • derivative point) := by
      apply integral_congr_ae
      filter_upwards [hequal] with point hpoint
      rw [hpoint]
    _ = _ := hresult
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hequal] with point hpoint
      rw [hpoint]

end

end JSPPenrose
