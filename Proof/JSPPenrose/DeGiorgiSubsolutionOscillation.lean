module

public import JSPPenrose.DeGiorgiSubsolutionClamps
public import JSPPenrose.DeGiorgiSubsolutionBound
public import JSPPenrose.DeGiorgiFiniteBands
public import JSPPenrose.DeGiorgiScaling

/-! One-sided oscillation reduction using the actual nonnegative-test inequality. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.DeGiorgi

noncomputable section
open TopologicalSpace
open scoped ENNReal NNReal
local instance phaseCoercionDeGiorgiSubsolutionOscillation {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} : CoeFun (EllipticPdes.testFunctions Ω) (fun _ => EuclideanSpace ℝ (Fin d) → ℝ) := ⟨fun t => t.val⟩

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem scaled_subsolution_weak_equation
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (graph : H1amb region)
    (coefficient : EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] EuclideanSpace ℝ (Fin dimension))
    (flux forcing : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
    (hflux : flux =ᵐ[volume.restrict region] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 region,
      (∀ᵐ point ∂volume.restrict region, 0 ≤ (test : H1amb region) 0 point) →
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) ≤ 0)
    (scalar : ℝ) (hscalar : 0 ≤ scalar) :
    ((scalar • flux : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region))
      =ᵐ[volume.restrict region] fun point =>
      coefficient point (vectorOfClasses (fun index => (scalar • graph) index.succ) point) -
        (scalar • forcing : Lp (EuclideanSpace ℝ (Fin dimension)) 2 (volume.restrict region)) point) ∧
    (∀ test : H01 region,
      (∀ᵐ point ∂volume.restrict region, 0 ≤ (test : H1amb region) 0 point) →
      inner ℝ (scalar • flux) (vectorOfClasses (fun index => (test : H1amb region) index.succ)) ≤ 0) := by
  have hgradient : vectorOfClasses (fun index => (scalar • graph) index.succ) =
      scalar • vectorOfClasses (fun index => graph index.succ) := by
    simpa only [PiLp.smul_apply] using vectorOfClasses_smul scalar (fun index => graph index.succ)
  constructor
  · rw [hgradient]
    filter_upwards [Lp.coeFn_smul scalar flux, Lp.coeFn_smul scalar forcing,
      Lp.coeFn_smul scalar (vectorOfClasses (fun index => graph index.succ)), hflux]
      with point hfluxAt hforcingAt hgradientAt hpoint
    rw [hfluxAt, hforcingAt, hgradientAt]
    simp only [Pi.smul_apply]
    rw [hpoint, map_smul, smul_sub]
  · intro test htest
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hscalar (hweak test htest)

private theorem norm_two_le_six_volume
    {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {measure : Measure X} [IsFiniteMeasure measure]
    (value : Lp V 2 measure) (hsix : MemLp value 6 measure) :
    ‖value‖ ≤ (eLpNorm value 6 measure).toReal * (measure.real univ) ^ (1 / 3 : ℝ) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (f := (value : X → V))
    (by norm_num : (2 : ℝ≥0∞) ≤ 6) (Lp.memLp value).aestronglyMeasurable
  have hfinite : eLpNorm (value : X → V) 6 measure *
      measure univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) ≠ ∞ := by
    exact ENNReal.mul_ne_top hsix.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top measure univ))
  have hreal := ENNReal.toReal_mono hfinite h
  rw [← Lp.norm_toLp (value : X → V) (Lp.memLp value), Lp.toLp_coeFn] at hreal
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow, measureReal_def,
    ENNReal.toReal_ofNat, show (1 / (2 : ℝ) - 1 / 6) = 1 / 3 by norm_num] using hreal

private theorem superlevel_energy_bound
    {X : Type*} [MeasurableSpace X] (measure : Measure X) [IsFiniteMeasure measure]
    (value : Lp ℝ 2 measure) (level width : ℝ) (hwidth : 0 ≤ width)
    (hupper : ∀ᵐ point ∂measure, value point ≤ level + width) :
    (∫ point, max (value point - level) 0 ^ 2 ∂measure) ≤
      width ^ 2 * measure.real {point | level ≤ value point} := by
  let active := {point | level ≤ value point}
  have hactive : MeasurableSet active :=
    measurableSet_le measurable_const (Lp.stronglyMeasurable value).measurable
  have hright : Integrable (active.indicator (fun _ : X => width ^ 2)) measure :=
    (integrable_const _).indicator hactive
  calc
    _ ≤ ∫ point, active.indicator (fun _ : X => width ^ 2) point ∂measure := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hright
      filter_upwards [hupper] with point hpoint
      by_cases habove : level ≤ value point
      · rw [indicator_of_mem habove, max_eq_left (sub_nonneg.mpr habove)]
        exact (sq_le_sq₀ (sub_nonneg.mpr habove) hwidth).mpr (by linarith)
      · rw [indicator_of_notMem habove, max_eq_right (by linarith)]
        norm_num
    _ = _ := by rw [integral_indicator_const _ hactive, smul_eq_mul]; ring

theorem exists_subsolution_upper_oscillation_reduction
    (center : EuclideanSpace ℝ (Fin 3))
    (innerRadius phaseRadius graphRadius outerRadius ellipticity coefficientBound lowMass : ℝ)
    (hinner : 0 ≤ innerRadius) (hphase : innerRadius < phaseRadius)
    (hgraph : phaseRadius < graphRadius) (houter : graphRadius < outerRadius)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hlowMass : 0 < lowMass) :
    ∃ sourceThreshold > 0, ∃ reduction > 0, reduction < 1 ∧
      ∀ (graph : H1amb (ball center outerRadius)), graph ∈ W12 (ball center outerRadius) →
      ∀ (coefficient : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (ball center outerRadius))),
      (∀ᵐ point ∂volume.restrict (ball center outerRadius), ∀ vector,
        ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) →
      (∀ᵐ point ∂volume.restrict (ball center outerRadius), ‖coefficient point‖ ≤ coefficientBound) →
      (flux =ᵐ[volume.restrict (ball center outerRadius)] fun point =>
        coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point) →
      (∀ test : H01 (ball center outerRadius),
        (∀ᵐ point ∂volume.restrict (ball center outerRadius),
          0 ≤ (test : H1amb (ball center outerRadius)) 0 point) →
        inner ℝ flux (vectorOfClasses (fun index => (test : H1amb (ball center outerRadius)) index.succ)) ≤ 0) →
      MemLp forcing 6 (volume.restrict (ball center outerRadius)) →
      (eLpNorm forcing 6 (volume.restrict (ball center outerRadius))).toReal ≤ sourceThreshold →
      (∀ᵐ point ∂volume.restrict (ball center outerRadius), graph 0 point ≤ 1) →
      lowMass ≤ (volume.restrict (ball center phaseRadius)).real {point | graph 0 point ≤ 0} →
      ∀ᵐ point ∂volume.restrict (ball center innerRadius), graph 0 point ≤ 1 - reduction := by
  have hphasePositive : 0 < phaseRadius := lt_of_le_of_lt hinner hphase
  have hgraphPositive : 0 < graphRadius := hphasePositive.trans hgraph
  obtain ⟨cutoffConstant, hcutoffConstant, hcutoffExists⟩ := exists_ball_test_gradient_bound
  obtain ⟨cutoff, hcutoff, hcutoffBounds, hone, hgradient⟩ :=
    hcutoffExists center hgraphPositive.le houter
  have hcutoffAbs (point : EuclideanSpace ℝ (Fin 3)) : |cutoff point| ≤ 1 :=
    (abs_of_nonneg (hcutoffBounds point).1).trans_le (hcutoffBounds point).2
  obtain ⟨graphBound, hgraphBound, hclamps⟩ := exists_uniform_subsolution_dyadic_clamps
    isOpen_ball isOpen_ball.measurableSet (ball_subset_ball houter.le)
    ellipticity coefficientBound (cutoffConstant / (outerRadius - graphRadius))
    hellipticity hcoefficientBound (by positivity) hcutoff
    (fun point hpoint => hone (ball_subset_closedBall hpoint)) hcutoffAbs hgradient
  obtain ⟨threshold, hthreshold, hsmallEnergy⟩ := exists_uniform_subsolution_small_energy_essential_upper_bound
    (region := ball center outerRadius) isOpen_ball ellipticity coefficientBound
    hellipticity hcoefficientBound center innerRadius phaseRadius hinner hphase
    (ball_subset_ball (hgraph.trans houter).le)
  obtain ⟨count, hcount, hbands⟩ := exists_finite_band_count (bound := graphBound) (by norm_num : 0 < 3)
    center hphasePositive hgraph hlowMass (by positivity : 0 < threshold / 4)
  let tail := dyadicTail count
  let volumeFactor := ((volume.restrict (ball center outerRadius)).real univ) ^ (1 / 3 : ℝ)
  let sourceThreshold := tail / (2 * (1 + volumeFactor))
  let reduction := tail / 2
  have htail : 0 < tail := dyadicTail_pos count
  have hvolumeFactor : 0 ≤ volumeFactor := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hsourceThreshold : 0 < sourceThreshold := by dsimp only [sourceThreshold]; positivity
  have hreduction : 0 < reduction := by dsimp only [reduction]; positivity
  have hreductionSmall : reduction < 1 := by
    have htailOne : tail ≤ 1 := dyadicTail_le_one count
    dsimp only [reduction]
    linarith
  refine ⟨sourceThreshold, hsourceThreshold, reduction, hreduction, hreductionSmall, ?_⟩
  intro graph hgraphMember coefficient flux forcing hcoercive hbound hflux hweak hforcing
    hforcingSmall hupper hlow
  let forcingNorm := (eLpNorm forcing 6 (volume.restrict (ball center outerRadius))).toReal
  have hforcingNonnegative : 0 ≤ forcingNorm := ENNReal.toReal_nonneg
  have hscaledForcingBound : (2 / tail) * forcingNorm ≤ 1 := by
    have hsmall : forcingNorm ≤ tail / 2 := by
      apply hforcingSmall.trans
      dsimp only [sourceThreshold]
      apply (div_le_div_iff₀ (by positivity : 0 < 2 * (1 + volumeFactor)) (by norm_num : (0 : ℝ) < 2)).mpr
      nlinarith
    exact (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans_eq (by field_simp [htail.ne'])
  have hforcingTwo : ‖forcing‖ ≤ tail := by
    have htwo := norm_two_le_six_volume forcing hforcing
    change ‖forcing‖ ≤ forcingNorm * volumeFactor at htwo
    apply htwo.trans
    apply (mul_le_mul_of_nonneg_right hforcingSmall hvolumeFactor).trans
    dsimp only [sourceThreshold]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + volumeFactor))).mpr
    nlinarith
  obtain ⟨clamped, hclampedBound, hclamped⟩ := hclamps count graph hgraphMember coefficient
    flux forcing hcoercive hbound hflux hweak hupper hforcingTwo
  have hsmallPhase := hbands (graph 0) (Lp.stronglyMeasurable (graph 0)).measurable
    (dyadicLevel 0) (dyadicLevel_strictMono 0) clamped hclampedBound hclamped
    (by simpa only [dyadicLevel_zero] using hlow)
  let scalar := 2 / tail
  let scaledGraph : H1amb (ball center outerRadius) := scalar • graph
  let scaledFlux := scalar • flux
  let scaledForcing := scalar • forcing
  have hscaledMember : scaledGraph ∈ W12 (ball center outerRadius) :=
    (W12 _).smul_mem _ hgraphMember
  obtain ⟨hscaledFlux, hscaledWeak⟩ := scaled_subsolution_weak_equation graph coefficient flux forcing hflux hweak scalar
    (by dsimp only [scalar]; positivity)
  obtain ⟨hscaledForcing, hscaledNorm⟩ := scaled_forcing_six forcing hforcing scalar
  have hscaledSmall : (eLpNorm scaledForcing 6 (volume.restrict (ball center outerRadius))).toReal ≤ 1 := by
    rw [hscaledNorm, abs_of_pos (by dsimp only [scalar]; positivity)]
    exact hscaledForcingBound
  let level := dyadicLevel 0 count
  have hvalueUpper : ∀ᵐ point ∂volume.restrict (ball center phaseRadius), graph 0 point ≤ level + tail := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (hgraph.trans houter).le) hupper] with point hpoint
    simpa only [level, tail, dyadicLevel, zero_add, sub_add_cancel] using hpoint
  let value : L2D (ball center phaseRadius) :=
    restrictL2 (extendL2 isOpen_ball.measurableSet (graph 0))
  have hvalue := coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet
    isOpen_ball.measurableSet (ball_subset_ball (hgraph.trans houter).le) (graph 0)
  have hvalueEnergy := superlevel_energy_bound (volume.restrict (ball center phaseRadius)) value level tail htail.le
    (by
      filter_upwards [hvalue, hvalueUpper] with point hvalueAt hupperAt
      change value point = graph 0 point at hvalueAt
      rwa [hvalueAt])
  have hinitial : (∫ point in ball center phaseRadius,
      max (scaledGraph 0 point - scalar * level) 0 ^ 2 ∂volume.restrict (ball center outerRadius)) ≤ threshold := by
    have hscaledAE := Lp.coeFn_smul scalar (graph 0)
    have hintegral : (∫ point in ball center phaseRadius,
        max (scaledGraph 0 point - scalar * level) 0 ^ 2 ∂volume.restrict (ball center outerRadius)) =
        scalar ^ 2 * ∫ point in ball center phaseRadius, max (graph 0 point - level) 0 ^ 2 := by
      rw [Measure.restrict_restrict_of_subset (ball_subset_ball (hgraph.trans houter).le), ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball (hgraph.trans houter).le) hscaledAE] with point hpoint
      change max ((scalar • graph 0) point - scalar * level) 0 ^ 2 = _
      rw [hpoint, Pi.smul_apply, smul_eq_mul]
      have hmax : max (scalar * graph 0 point - scalar * level) 0 = scalar * max (graph 0 point - level) 0 := by
        simpa only [mul_sub, mul_zero] using
          (mul_max_of_nonneg (graph 0 point - level) 0 (by dsimp only [scalar]; positivity)).symm
      rw [hmax, mul_pow]
    rw [hintegral]
    have horiginalEnergy : (∫ point in ball center phaseRadius, max (graph 0 point - level) 0 ^ 2) ≤
        tail ^ 2 * (volume.restrict (ball center phaseRadius)).real {point | level ≤ graph 0 point} := by
      convert hvalueEnergy using 1
      · apply integral_congr_ae
        filter_upwards [hvalue] with point hpoint
        rw [hpoint]
      · apply congrArg (fun amount : ℝ => tail ^ 2 * amount)
        apply congrArg ENNReal.toReal
        apply measure_congr
        filter_upwards [hvalue] with point hpoint
        change (level ≤ graph 0 point) ↔ (level ≤ value point)
        change value point = graph 0 point at hpoint
        rw [hpoint]
    calc
      scalar ^ 2 * (∫ point in ball center phaseRadius, max (graph 0 point - level) 0 ^ 2) ≤
          scalar ^ 2 * (tail ^ 2 * (volume.restrict (ball center phaseRadius)).real
            {point | level ≤ graph 0 point}) := mul_le_mul_of_nonneg_left horiginalEnergy (sq_nonneg _)
      _ = 4 * (volume.restrict (ball center phaseRadius)).real {point | level ≤ graph 0 point} := by
        dsimp only [scalar]
        field_simp [htail.ne']; ring
      _ ≤ threshold := by linarith [hsmallPhase]
  have hscaledBound := hsmallEnergy coefficient scaledGraph hscaledMember scaledFlux scaledForcing
    hcoercive hbound hscaledFlux hscaledWeak hscaledForcing hscaledSmall (scalar * level) hinitial
  filter_upwards [hscaledBound, ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball (hphase.trans (hgraph.trans houter)).le) (Lp.coeFn_smul scalar (graph 0))]
    with point hpoint hscaledAt
  change (scalar • graph 0) point ≤ scalar * level + 1 at hpoint
  rw [hscaledAt, Pi.smul_apply, smul_eq_mul] at hpoint
  have hscalarPositive : 0 < scalar := by dsimp only [scalar]; positivity
  have hdiv : graph 0 point ≤ level + 1 / scalar := by
    calc
      _ ≤ (scalar * level + 1) / scalar := (le_div_iff₀ hscalarPositive).mpr (by nlinarith)
      _ = _ := by field_simp [hscalarPositive.ne']
  have honeScalar : 1 / scalar = tail / 2 := by dsimp only [scalar]; field_simp [htail.ne']
  rw [honeScalar] at hdiv
  dsimp only [level, dyadicLevel] at hdiv
  change graph 0 point ≤ 1 - tail / 2
  change graph 0 point ≤ 0 + 1 - tail + tail / 2 at hdiv
  linarith

end

end JSPPenrose.DeGiorgi
