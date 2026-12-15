module

public import JSPPenrose.ExponentialWeakTest
public import JSPPenrose.NaturalGrowthExponentialFlux
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-! Exponential weak subsolutions with an L1 natural-growth source and measurable flux. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes EllipticPdes.Sobolev

variable {dimension : ℕ}

private theorem integrable_inner_of_memLp
    {region : Set (EuclideanSpace ℝ (Fin dimension))}
    {first second : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension)}
    (hfirst : MemLp first 2 (volume.restrict region))
    (hsecond : MemLp second 2 (volume.restrict region)) :
    Integrable (fun point => inner ℝ (first point) (second point)) (volume.restrict region) := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hfirst.toLp first) (hsecond.toLp second)).congr
  filter_upwards [hfirst.coeFn_toLp, hsecond.coeFn_toLp] with point hleft hright
  rw [hleft, hright]

theorem natural_growth_exponential_weak_subsolution
    {region : Set (EuclideanSpace ℝ (Fin dimension))} (hregion : IsOpen region)
    (principal drift : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    (value : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (derivative : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension))
    (source measureDensity : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hweak : HasWeakFDerivOn ⟨region, hregion⟩ value
      (fun point => innerSL ℝ (derivative point)) volume)
    (hvalue : Measurable value) (hderivative : MemLp derivative 2 (volume.restrict region))
    (hsource : Integrable source (volume.restrict region))
    (hmeasure : Integrable measureDensity (volume.restrict region))
    (hequation : ∀ test : testFunctions region,
      (∫ point in region, inner ℝ ((principal + drift) point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) =
          ∫ point in region, -source point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)
    (bound ellipticity driftBound sourceBound rate : ℝ)
    (hbound : 0 ≤ bound) (hellipticity : 0 < ellipticity)
    (hbounded : ∀ᵐ point ∂volume.restrict region, |value point| ≤ bound)
    (hsourceGrowth : ∀ᵐ point ∂volume.restrict region,
      |source point| ≤ sourceBound * (1 + ‖derivative point‖ ^ 2) + measureDensity point)
    (hcoercive : ∀ᵐ point ∂volume.restrict region,
      ellipticity * ‖derivative point‖ ^ 2 ≤ inner ℝ (derivative point) (principal point))
    (hdrift : ∀ᵐ point ∂volume.restrict region, ‖drift point‖ ≤ driftBound)
    (hrate : 2 * sourceBound ≤ |rate| * ellipticity)
    (test : testFunctions region) (htestNonnegative : ∀ point, 0 ≤ (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) :
    (∫ point in region, rate * Real.exp (rate * value point) *
      inner ℝ (principal point) (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) ≤
      -(∫ point in region, rate * Real.exp (rate * value point) *
        inner ℝ (drift point) (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) +
      ∫ point in region, Real.exp (rate * value point) *
        (|rate| * (sourceBound + measureDensity point) +
          rate ^ 2 * driftBound ^ 2 / (2 * ellipticity)) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point := by
  let weight := fun point => Real.exp (rate * value point)
  let weightBound := Real.exp (|rate| * bound)
  have hweightMeasurable : Measurable weight :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hvalue)
  have hweightBound : ∀ᵐ point ∂volume.restrict region, ‖weight point‖ ≤ weightBound := by
    filter_upwards [hbounded] with point hpoint
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      rate * value point ≤ |rate * value point| := le_abs_self _
      _ = |rate| * |value point| := abs_mul _ _
      _ ≤ |rate| * bound := mul_le_mul_of_nonneg_left hpoint (abs_nonneg _)
  obtain ⟨testBound, htestBound⟩ := test.property.2.1.exists_bound_of_continuous test.property.1.continuous
  have htestMeasurable : AEStronglyMeasurable
      (test : EuclideanSpace ℝ (Fin dimension) → ℝ) (volume.restrict region) :=
    test.property.1.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hweightedIntegral {function : EuclideanSpace ℝ (Fin dimension) → ℝ}
      (hfunction : Integrable function (volume.restrict region)) :
      Integrable (fun point => weight point * function point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) (volume.restrict region) :=
    (hfunction.bdd_mul hweightMeasurable.aestronglyMeasurable hweightBound).mul_bdd
      htestMeasurable (Eventually.of_forall htestBound)
  have htestGradientMem : MemLp
      (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ)) 2 (volume.restrict region) :=
    ((continuous_gradient_of_mem test.property).memLp_of_hasCompactSupport
      (hasCompactSupport_gradient_of_mem test.property)).mono_measure Measure.restrict_le_self
  have hprincipalTest := integrable_inner_of_memLp (Lp.memLp principal) htestGradientMem
  have hdriftTest := integrable_inner_of_memLp (Lp.memLp drift) htestGradientMem
  have hprincipalPair := integrable_inner_of_memLp hderivative (Lp.memLp principal)
  have hdriftPair := integrable_inner_of_memLp hderivative (Lp.memLp drift)
  have hprincipalIntegral : Integrable (fun point => rate * weight point *
      inner ℝ (principal point) (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point))
      (volume.restrict region) := by
    have h := (hprincipalTest.bdd_mul hweightMeasurable.aestronglyMeasurable hweightBound).const_mul rate
    simpa only [mul_assoc] using h
  have hdriftIntegral : Integrable (fun point => rate * weight point *
      inner ℝ (drift point) (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point))
      (volume.restrict region) := by
    have h := (hdriftTest.bdd_mul hweightMeasurable.aestronglyMeasurable hweightBound).const_mul rate
    simpa only [mul_assoc] using h
  have hsourceIntegral := (hweightedIntegral hsource).const_mul (-rate)
  have htestIntegral : Integrable
      (test : EuclideanSpace ℝ (Fin dimension) → ℝ) (volume.restrict region) :=
    (test.property.1.continuous.integrable_of_hasCompactSupport test.property.2.1).mono_measure
      Measure.restrict_le_self
  have hmajorBase : Integrable
      (fun point => (|rate| * sourceBound + rate ^ 2 * driftBound ^ 2 / (2 * ellipticity)) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point +
        |rate| * (measureDensity point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) (volume.restrict region) :=
    (htestIntegral.const_mul _).add
      ((hmeasure.mul_bdd htestMeasurable (Eventually.of_forall htestBound)).const_mul |rate|)
  have hmajorIntegral : Integrable (fun point => weight point *
      (|rate| * (sourceBound + measureDensity point) +
        rate ^ 2 * driftBound ^ 2 / (2 * ellipticity)) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) (volume.restrict region) := by
    apply (hmajorBase.bdd_mul hweightMeasurable.aestronglyMeasurable hweightBound).congr
    filter_upwards with point
    ring
  have habsorb : ∀ᵐ point ∂volume.restrict region,
      -rate * weight point * source point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point -
          rate ^ 2 * weight point *
            (inner ℝ (derivative point) (principal point) + inner ℝ (derivative point) (drift point)) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point ≤
        weight point * (|rate| * (sourceBound + measureDensity point) +
          rate ^ 2 * driftBound ^ 2 / (2 * ellipticity)) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point := by
    filter_upwards [hsourceGrowth, hcoercive, hdrift] with point hsourcePoint hcoercivePoint hdriftPoint
    have hinner : -driftBound * ‖derivative point‖ ≤ inner ℝ (derivative point) (drift point) := by
      have hcauchy := (abs_le.mp (abs_real_inner_le_norm (derivative point) (drift point))).1
      have hnorm := mul_le_mul_of_nonneg_left hdriftPoint (norm_nonneg (derivative point))
      nlinarith only [hcauchy, hnorm]
    have h := natural_growth_exponential_remainder_bound (rate := rate)
      (size := ‖derivative point‖) (weight := weight point) (source := source point)
      (principalPair := inner ℝ (derivative point) (principal point))
      (driftPair := inner ℝ (derivative point) (drift point))
      (ellipticity := ellipticity) (driftBound := driftBound) (sourceBound := sourceBound)
      (measureDensity := measureDensity point) (Real.exp_pos _).le hellipticity
      hsourcePoint hcoercivePoint hinner hrate
    nlinarith only [mul_le_mul_of_nonneg_right h (htestNonnegative point)]
  have hsourceTerm : Integrable (fun point => -rate * weight point * source point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)
      (volume.restrict region) := by convert hsourceIntegral using 1 <;> funext point <;> ring
  have hpairTerm : Integrable (fun point => rate ^ 2 * weight point *
      (inner ℝ (derivative point) (principal point) + inner ℝ (derivative point) (drift point)) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)
      (volume.restrict region) := by
    have h := (hweightedIntegral (hprincipalPair.add hdriftPair)).const_mul (rate ^ 2)
    convert h using 1 <;> funext point <;> simp only [Pi.add_apply] <;> ring
  have hintegrated := integral_mono_ae (hsourceTerm.sub hpairTerm) hmajorIntegral habsorb
  simp only [Pi.sub_apply] at hintegrated
  rw [integral_sub hsourceTerm hpairTerm] at hintegrated
  have htestIdentity := exponential_weak_test_identity_of_ae_bound hregion (principal + drift)
    hsource.neg hequation value derivative hweak hvalue hderivative bound hbound hbounded rate test
  have htestLeft :
      (∫ point in region, inner ℝ ((principal + drift) point)
        ((rate * weight point) • gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point +
          (rate ^ 2 * weight point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) • derivative point)) =
        (∫ point in region, rate * weight point *
          inner ℝ (principal point) (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) +
        (∫ point in region, rate * weight point *
          inner ℝ (drift point) (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) +
        ∫ point in region, rate ^ 2 * weight point *
          (inner ℝ (derivative point) (principal point) + inner ℝ (derivative point) (drift point)) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point := by
    have hspl := integral_add (hprincipalIntegral.add hdriftIntegral) hpairTerm
    simp only [Pi.add_apply] at hspl
    rw [← integral_add hprincipalIntegral hdriftIntegral, ← hspl]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add principal drift] with point hpoint
    rw [hpoint]
    simp only [Pi.add_apply, inner_add_left, inner_add_right, real_inner_smul_right]
    rw [real_inner_comm (principal point) (derivative point),
      real_inner_comm (drift point) (derivative point)]
    ring
  have htestRight :
      (∫ point in region, -source point * (rate * weight point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) =
        ∫ point in region, -rate * weight point * source point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point := by
    apply integral_congr_ae
    filter_upwards with point
    ring
  simp only [Pi.neg_apply] at htestIdentity
  rw [htestLeft, htestRight] at htestIdentity
  dsimp only [weight] at htestIdentity hintegrated
  linarith only [htestIdentity, hintegrated]

theorem natural_growth_exponential_weak_subsolution_of_measurable_coefficient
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
    (hequation : ∀ test : testFunctions region,
      (∫ point in region, inner ℝ (coefficient point (derivative point) + drift point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) =
          ∫ point in region, -source point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)
    (bound ellipticity driftBound sourceBound rate : ℝ)
    (hbound : 0 ≤ bound) (hellipticity : 0 < ellipticity)
    (hbounded : ∀ᵐ point ∂volume.restrict region, |value point| ≤ bound)
    (hsourceGrowth : ∀ᵐ point ∂volume.restrict region,
      |source point| ≤ sourceBound * (1 + ‖derivative point‖ ^ 2) + measureDensity point)
    (hcoercive : ∀ᵐ point ∂volume.restrict region, ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector (coefficient point vector))
    (hdrift : ∀ᵐ point ∂volume.restrict region, ‖drift point‖ ≤ driftBound)
    (hrate : 2 * sourceBound ≤ |rate| * ellipticity)
    (test : testFunctions region) (htestNonnegative : ∀ point, 0 ≤ (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point) :
    (∫ point in region, rate * Real.exp (rate * value point) *
      inner ℝ (coefficient point (derivative point))
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) ≤
      -(∫ point in region, rate * Real.exp (rate * value point) *
        inner ℝ (drift point) (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) +
      ∫ point in region, Real.exp (rate * value point) *
        (|rate| * (sourceBound + measureDensity point) +
          rate ^ 2 * driftBound ^ 2 / (2 * ellipticity)) * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point := by
  have hprincipalMeasurable : AEStronglyMeasurable
      (fun point => coefficient point (derivative point)) (volume.restrict region) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hcoefficient.prodMk hderivative.aestronglyMeasurable)
  have hprincipal : MemLp (fun point => coefficient point (derivative point))
      2 (volume.restrict region) := by
    apply hderivative.of_le_mul (c := coefficientBound) hprincipalMeasurable
    filter_upwards [hcoefficientBound] with point hpoint
    exact ((coefficient point).le_opNorm (derivative point)).trans
      (mul_le_mul_of_nonneg_right hpoint (norm_nonneg _))
  let principal := hprincipal.toLp (fun point => coefficient point (derivative point))
  have hequal : principal =ᵐ[volume.restrict region]
      fun point => coefficient point (derivative point) := hprincipal.coeFn_toLp
  have hprincipalCoercive : ∀ᵐ point ∂volume.restrict region,
      ellipticity * ‖derivative point‖ ^ 2 ≤ inner ℝ (derivative point) (principal point) := by
    filter_upwards [hcoercive, hequal] with point hpoint hequalPoint
    rw [hequalPoint]
    exact hpoint (derivative point)
  have hequationLp (test : testFunctions region) :
      (∫ point in region, inner ℝ ((principal + drift) point)
        (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) =
          ∫ point in region, -source point * (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point := by
    rw [← hequation test]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add principal drift, hequal] with point hadd hequalPoint
    rw [hadd, Pi.add_apply, hequalPoint]
  have hresult := natural_growth_exponential_weak_subsolution hregion principal drift value derivative
    source measureDensity hweak hvalue hderivative hsource hmeasure hequationLp
    bound ellipticity driftBound sourceBound rate hbound hellipticity hbounded hsourceGrowth
    hprincipalCoercive hdrift hrate test htestNonnegative
  have hleft :
      (∫ point in region, rate * Real.exp (rate * value point) *
        inner ℝ (principal point) (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) =
      (∫ point in region, rate * Real.exp (rate * value point) *
        inner ℝ (coefficient point (derivative point))
          (gradient (test : EuclideanSpace ℝ (Fin dimension) → ℝ) point)) := by
    apply integral_congr_ae
    filter_upwards [hequal] with point hpoint
    rw [hpoint]
  rwa [hleft] at hresult

end

end JSPPenrose
