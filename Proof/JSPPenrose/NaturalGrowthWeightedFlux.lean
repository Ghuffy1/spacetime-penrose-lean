module

public import JSPPenrose.NaturalGrowthWeakSubsolution

/-! The actual exponential weak gradient and its uniformly bounded source density. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology RealInnerProductSpace
open EllipticPdes EllipticPdes.Sobolev

variable {dimension : ℕ}

theorem bounded_exponential_weak_gradient
    {region : Set (EuclideanSpace ℝ (Fin dimension))} (hregion : IsOpen region)
    (value : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (derivative : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension))
    (hweak : HasWeakFDerivOn ⟨region, hregion⟩ value
      (fun point => innerSL ℝ (derivative point)) volume)
    (hvalue : Measurable value) (hderivative : MemLp derivative 2 (volume.restrict region))
    (bound rate : ℝ) (hbound : 0 ≤ bound)
    (hbounded : ∀ᵐ point ∂volume.restrict region, |value point| ≤ bound) :
    HasWeakFDerivOn ⟨region, hregion⟩ (fun point => Real.exp (rate * value point))
      (fun point => innerSL ℝ ((rate * Real.exp (rate * value point)) • derivative point)) volume ∧
    MemLp (fun point => (rate * Real.exp (rate * value point)) • derivative point)
      2 (volume.restrict region) := by
  let boundedValue := fun point => max (-bound) (min bound (value point))
  have hequal : value =ᵐ[volume.restrict region] boundedValue := by
    filter_upwards [hbounded] with point hpoint
    obtain ⟨hlower, hupper⟩ := abs_le.mp hpoint
    simp only [boundedValue, min_eq_right hupper, max_eq_right hlower]
  have hboundedValue : ∀ point ∈ region, |boundedValue point| ≤ bound := by
    intro point _
    exact abs_le.mpr ⟨le_max_left _ _,
      max_le ((neg_nonpos.mpr hbound).trans hbound) (min_le_left _ _)⟩
  let function := fun realValue : ℝ => Real.exp (rate * realValue)
  have hfunction : ContDiff ℝ 1 function :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hfunctionDerivative (realValue : ℝ) : deriv function realValue =
      rate * Real.exp (rate * realValue) := by
    have h := ((hasDerivAt_id realValue).const_mul rate).exp
    simpa only [function,id_eq, mul_one, mul_comm] using h.deriv
  have hcomposition := VectorWeakChain.comp_of_compact_image
    (hweak.congr_ae hequal EventuallyEq.rfl) ⊤ function hfunction.contDiffOn
    (closedBall (0 : ℝ) bound) (isCompact_closedBall _ _) (subset_univ _)
    (fun point hpoint => by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hboundedValue point hpoint)
  have hcomposed : HasWeakFDerivOn ⟨region, hregion⟩
      (fun point => Real.exp (rate * boundedValue point))
      (fun point => innerSL ℝ ((rate * Real.exp (rate * boundedValue point)) • derivative point)) volume := by
    apply hcomposition.congr_ae EventuallyEq.rfl
    filter_upwards with point
    ext direction
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      real_inner_smul_left, fderiv_eq_deriv_mul, hfunctionDerivative]
  have hgradient : HasWeakFDerivOn ⟨region, hregion⟩
      (fun point => Real.exp (rate * value point))
      (fun point => innerSL ℝ ((rate * Real.exp (rate * value point)) • derivative point)) volume := by
    apply hcomposed.congr_ae
    · filter_upwards [hequal] with point hpoint
      rw [hpoint]
    · filter_upwards [hequal] with point hpoint
      rw [hpoint]
  refine ⟨hgradient, ?_⟩
  apply hderivative.of_le_mul (c := |rate| * Real.exp (|rate| * bound))
    (((measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul hvalue))).aestronglyMeasurable).smul
        hderivative.aestronglyMeasurable)
  filter_upwards [hbounded] with point hpoint
  have hexponential : Real.exp (rate * value point) ≤ Real.exp (|rate| * bound) := by
    apply Real.exp_le_exp.mpr
    calc
      rate * value point ≤ |rate * value point| := le_abs_self _
      _ = |rate| * |value point| := abs_mul _ _
      _ ≤ |rate| * bound := mul_le_mul_of_nonneg_left hpoint (abs_nonneg _)
  change ‖(rate * Real.exp (rate * value point)) • derivative point‖ ≤ _
  rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexponential (abs_nonneg _)) (norm_nonneg _)

theorem exponential_natural_growth_density_le
    (bound ellipticity driftBound sourceBound rate value measureDensity : ℝ)
    (hellipticity : 0 < ellipticity) (hsourceBound : 0 ≤ sourceBound)
    (hmeasure : 0 ≤ measureDensity) (hvalue : |value| ≤ bound) :
    Real.exp (rate * value) *
        (|rate| * (sourceBound + measureDensity) + rate ^ 2 * driftBound ^ 2 / (2 * ellipticity)) ≤
      Real.exp (|rate| * bound) *
          (|rate| * sourceBound + rate ^ 2 * driftBound ^ 2 / (2 * ellipticity)) +
        (Real.exp (|rate| * bound) * |rate|) * measureDensity := by
  have hexponential : Real.exp (rate * value) ≤ Real.exp (|rate| * bound) := by
    apply Real.exp_le_exp.mpr
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hvalue (abs_nonneg _))
  have hnonnegative : 0 ≤
      |rate| * (sourceBound + measureDensity) + rate ^ 2 * driftBound ^ 2 / (2 * ellipticity) := by
    positivity
  calc
    _ ≤ Real.exp (|rate| * bound) *
        (|rate| * (sourceBound + measureDensity) + rate ^ 2 * driftBound ^ 2 / (2 * ellipticity)) :=
      mul_le_mul_of_nonneg_right hexponential hnonnegative
    _ = _ := by ring

theorem natural_growth_weighted_flux_subsolution
    (bound ellipticity driftBound sourceBound rate : ℝ)
    (hbound : 0 ≤ bound) (hellipticity : 0 < ellipticity)
    (hsourceBound : 0 ≤ sourceBound) (hrate : 2 * sourceBound ≤ |rate| * ellipticity)
    {region : Set (EuclideanSpace ℝ (Fin dimension))} (hregion : IsOpen region)
    (coefficient : EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] EuclideanSpace ℝ (Fin dimension))
    (hcoefficient : AEStronglyMeasurable coefficient (volume.restrict region))
    (coefficientBound : ℝ)
    (hcoefficientBound : ∀ᵐ point ∂volume.restrict region, ‖coefficient point‖ ≤ coefficientBound)
    (drift : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    (value : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (derivative : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension))
    (source measureDensity : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hweak : HasWeakFDerivOn ⟨region, hregion⟩ value
      (fun point => innerSL ℝ (derivative point)) volume)
    (hvalue : Measurable value) (hderivative : MemLp derivative 2 (volume.restrict region))
    (hsource : Integrable source (volume.restrict region))
    (hmeasure : Integrable measureDensity (volume.restrict region))
    (hmeasureNonnegative : ∀ᵐ point ∂volume.restrict region, 0 ≤ measureDensity point)
    (hequation : ∀ test : testFunctions region,
      (∫ point in region, inner ℝ (coefficient point (derivative point) + drift point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) =
          ∫ point in region, -source point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)
    (hbounded : ∀ᵐ point ∂volume.restrict region, |value point| ≤ bound)
    (hsourceGrowth : ∀ᵐ point ∂volume.restrict region,
      |source point| ≤ sourceBound * (1 + ‖derivative point‖ ^ 2) + measureDensity point)
    (hcoercive : ∀ᵐ point ∂volume.restrict region, ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector (coefficient point vector))
    (hdrift : ∀ᵐ point ∂volume.restrict region, ‖drift point‖ ≤ driftBound) :
    HasWeakFDerivOn ⟨region, hregion⟩ (fun point => Real.exp (rate * value point))
        (fun point => innerSL ℝ ((rate * Real.exp (rate * value point)) • derivative point)) volume ∧
      MemLp (fun point => (rate * Real.exp (rate * value point)) • derivative point)
        2 (volume.restrict region) ∧
      ∀ test : testFunctions region, (∀ point, 0 ≤ (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) →
        (∫ point in region, inner ℝ
          (coefficient point ((rate * Real.exp (rate * value point)) • derivative point) +
            (rate * Real.exp (rate * value point)) • drift point)
          (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) ≤
            ∫ point in region,
              (Real.exp (|rate| * bound) *
                  (|rate| * sourceBound + rate ^ 2 * driftBound ^ 2 / (2 * ellipticity)) +
                (Real.exp (|rate| * bound) * |rate|) * measureDensity point) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point := by
  obtain ⟨hexponentialWeak, hexponentialMem⟩ :=
    bounded_exponential_weak_gradient hregion value derivative hweak hvalue hderivative
      bound rate hbound hbounded
  refine ⟨hexponentialWeak, hexponentialMem, ?_⟩
  intro test htestNonnegative
  let weight := fun point => Real.exp (rate * value point)
  let weightBound := Real.exp (|rate| * bound)
  have hweightMeasurable : Measurable weight :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hvalue)
  have hweightBound : ∀ᵐ point ∂volume.restrict region, ‖weight point‖ ≤ weightBound := by
    filter_upwards [hbounded] with point hpoint
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hpoint (abs_nonneg _))
  have hprincipal : MemLp (fun point => coefficient point (derivative point))
      2 (volume.restrict region) := by
    apply hderivative.of_le_mul (c := coefficientBound)
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hcoefficient.prodMk hderivative.aestronglyMeasurable))
    filter_upwards [hcoefficientBound] with point hpoint
    exact ((coefficient point).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hpoint (norm_nonneg _))
  have hgradientMem : MemLp (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ))
      2 (volume.restrict region) :=
    ((continuous_gradient_of_mem test.property).memLp_of_hasCompactSupport
      (hasCompactSupport_gradient_of_mem test.property)).mono_measure Measure.restrict_le_self
  have hinner {field : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension)}
      (hfield : MemLp field 2 (volume.restrict region)) :
      Integrable (fun point => inner ℝ (field point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) (volume.restrict region) := by
    apply (L2.integrable_inner (𝕜 := ℝ) (hfield.toLp field)
      (hgradientMem.toLp (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ)))).congr
    filter_upwards [hfield.coeFn_toLp, hgradientMem.coeFn_toLp] with point hfirst hsecond
    rw [hfirst, hsecond]
  have hprincipalIntegral : Integrable (fun point => rate * weight point *
      inner ℝ (coefficient point (derivative point))
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point))
      (volume.restrict region) := by
    simpa only [mul_assoc] using ((hinner hprincipal).bdd_mul
      hweightMeasurable.aestronglyMeasurable hweightBound).const_mul rate
  have hdriftIntegral : Integrable (fun point => rate * weight point *
      inner ℝ (drift point) (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point))
      (volume.restrict region) := by
    simpa only [mul_assoc] using ((hinner (Lp.memLp drift)).bdd_mul
      hweightMeasurable.aestronglyMeasurable hweightBound).const_mul rate
  obtain ⟨testBound, htestBound⟩ :=
    test.property.2.1.exists_bound_of_continuous test.property.1.continuous
  have htestMeasurable : AEStronglyMeasurable
      (test : EuclideanSpace ℝ (Fin dimension) → ℝ) (volume.restrict region) :=
    test.property.1.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have htestIntegral : Integrable
      (test : EuclideanSpace ℝ (Fin dimension) → ℝ) (volume.restrict region) :=
    (test.property.1.continuous.integrable_of_hasCompactSupport test.property.2.1).mono_measure
      Measure.restrict_le_self
  have hbaseIntegral : Integrable (fun point =>
      (|rate| * sourceBound + rate ^ 2 * driftBound ^ 2 / (2 * ellipticity)) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point +
        |rate| * (measureDensity point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) (volume.restrict region) :=
    (htestIntegral.const_mul _).add
      ((hmeasure.mul_bdd htestMeasurable (Eventually.of_forall htestBound)).const_mul |rate|)
  have hmajorIntegral : Integrable (fun point => weight point *
      (|rate| * (sourceBound + measureDensity point) +
        rate ^ 2 * driftBound ^ 2 / (2 * ellipticity)) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) (volume.restrict region) := by
    apply (hbaseIntegral.bdd_mul hweightMeasurable.aestronglyMeasurable hweightBound).congr
    filter_upwards with point
    ring
  have hcommonIntegral : Integrable (fun point =>
      (weightBound * (|rate| * sourceBound + rate ^ 2 * driftBound ^ 2 / (2 * ellipticity)) +
        (weightBound * |rate|) * measureDensity point) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) (volume.restrict region) := by
    apply (hbaseIntegral.const_mul weightBound).congr
    filter_upwards with point
    ring
  have hmajor := integral_mono_ae hmajorIntegral hcommonIntegral (by
    filter_upwards [hbounded, hmeasureNonnegative] with point hpoint hmeasurePoint
    exact mul_le_mul_of_nonneg_right
      (exponential_natural_growth_density_le bound ellipticity driftBound sourceBound rate
        (value point) (measureDensity point) hellipticity hsourceBound hmeasurePoint hpoint)
      (htestNonnegative point))
  have hsubsolution := natural_growth_exponential_weak_subsolution_of_measurable_coefficient
    hregion coefficient hcoefficient coefficientBound hcoefficientBound drift value derivative
    source measureDensity hweak hvalue hderivative hsource hmeasure hequation
    bound ellipticity driftBound sourceBound rate hbound hellipticity hbounded hsourceGrowth
    hcoercive hdrift hrate test htestNonnegative
  have hleft :
      (∫ point in region, inner ℝ
        (coefficient point ((rate * weight point) • derivative point) + (rate * weight point) • drift point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) =
      (∫ point in region, rate * weight point * inner ℝ (coefficient point (derivative point))
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) +
      (∫ point in region, rate * weight point * inner ℝ (drift point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) := by
    rw [← integral_add hprincipalIntegral hdriftIntegral]
    apply integral_congr_ae
    filter_upwards with point
    simp only [map_smul, inner_add_left, real_inner_smul_left]
  rw [hleft]
  linarith only [hsubsolution, hmajor]

end

end JSPPenrose
