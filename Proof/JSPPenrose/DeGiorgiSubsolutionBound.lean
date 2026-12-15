module

public import JSPPenrose.DeGiorgiSubsolutionStep
public import JSPPenrose.DeGiorgiEssentialBound

/-! A common small-energy threshold for measurable elliptic subsolutions. -/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section
open TopologicalSpace
open scoped ENNReal NNReal
local instance phaseCoercionDeGiorgiSubsolutionBound {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} : CoeFun (EllipticPdes.testFunctions Ω) (fun _ => EuclideanSpace ℝ (Fin d) → ℝ) := ⟨fun t => t.val⟩

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem subsolution_intermediate_level_energy_recurrence
    {region : Set (EuclideanSpace ℝ (Fin 3))}
    (hregion : IsOpen region) [IsFiniteMeasure (volume.restrict region)]
    (graph : H1amb region) (hgraph : graph ∈ W12 region)
    (coefficient : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict region))
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hcoercive : ∀ᵐ point ∂volume.restrict region, ∀ vector,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector)
    (hbound : ∀ᵐ point ∂volume.restrict region, ‖coefficient point‖ ≤ coefficientBound)
    (hflux : flux =ᵐ[volume.restrict region] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 region,
      (∀ᵐ point ∂volume.restrict region, 0 ≤ (test : H1amb region) 0 point) →
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) ≤ 0)
    (hforcingSix : MemLp forcing 6 (volume.restrict region))
    (lower middle higher : ℝ) (hlower : lower < middle) (hhigher : middle < higher)
    {cutoff : EuclideanSpace ℝ (Fin 3) → ℝ} (hcutoff : IsTestFn region cutoff)
    (outer innerSet : Set (EuclideanSpace ℝ (Fin 3)))
    (houter : MeasurableSet outer) (hinner : MeasurableSet innerSet) (hnested : innerSet ⊆ outer)
    (hsupport : tsupport cutoff ⊆ outer)
    (hcutoffBounds : ∀ point, 0 ≤ cutoff point ∧ cutoff point ≤ 1)
    (hcutoffOne : EqOn cutoff (fun _ => 1) innerSet)
    (gradientBound : ℝ) (hgradientBound : 0 ≤ gradientBound)
    (hgradient : ∀ point, ‖gradient cutoff point‖ ≤ gradientBound) :
    let energy := ∫ point in outer, max (graph 0 point - lower) 0 ^ 2 ∂volume.restrict region
    let constant := 6 * (EllipticPdes.Embedding.sobolevConst 3 : ℝ) ^ 2 *
      ((2 / ellipticity * (4 * coefficientBound ^ 2 / ellipticity + 1) + 1) +
        (2 / ellipticity * (1 / ellipticity + 1)))
    (∫ point in innerSet, max (graph 0 point - higher) 0 ^ 2 ∂volume.restrict region) ≤
      constant *
        (gradientBound ^ 2 / ((higher - lower) ^ 2) ^ (2 / 3 : ℝ) * energy ^ (5 / 3 : ℝ) +
          (eLpNorm forcing 6 (volume.restrict region)).toReal ^ 2 /
            (((middle - lower) ^ 2) ^ (2 / 3 : ℝ) * ((higher - lower) ^ 2) ^ (2 / 3 : ℝ)) *
              energy ^ (4 / 3 : ℝ)) := by
  classical
  dsimp only
  let measure := volume.restrict region
  let value : EuclideanSpace ℝ (Fin 3) → ℝ := graph 0
  let energy := ∫ point in outer, max (value point - lower) 0 ^ 2 ∂measure
  let firstMeasure := (measure (outer ∩ {point | middle < value point})).toReal
  let secondMeasure := (measure (innerSet ∩ {point | higher < value point})).toReal
  let firstCoefficient := 2 / ellipticity * (4 * coefficientBound ^ 2 / ellipticity + 1) + 1
  let secondCoefficient := 2 / ellipticity * (1 / ellipticity + 1)
  let sobolev := 6 * (EllipticPdes.Embedding.sobolevConst 3 : ℝ) ^ 2
  have hfirstCoefficient : 0 ≤ firstCoefficient := by dsimp only [firstCoefficient]; positivity
  have hsecondCoefficient : 0 ≤ secondCoefficient := by dsimp only [secondCoefficient]; positivity
  have hsobolev : 0 ≤ sobolev := by dsimp only [sobolev]; positivity
  have hvalue : MemLp value 2 measure := Lp.memLp (graph 0)
  have hlowTrunc : MemLp (fun point => max (value point - lower) 0) 2 measure :=
    (hvalue.sub (memLp_const lower)).pos_part
  have henergy : 0 ≤ energy := integral_nonneg fun _ => sq_nonneg _
  have hmiddleEnergy : (∫ point in outer, max (value point - middle) 0 ^ 2 ∂measure) ≤ energy := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (hlowTrunc.integrable_sq.mono_measure (Measure.restrict_le_self (s := outer)))
    filter_upwards [] with point
    apply (sq_le_sq₀ (le_max_right _ _) (le_max_right _ _)).mpr
    exact max_le_max (by linarith) le_rfl
  have hfirstGap : (middle - lower) ^ 2 * firstMeasure ≤ energy :=
    superlevel_gap_measure measure value hvalue lower middle hlower outer houter
  have hsecondGap : (higher - lower) ^ 2 * secondMeasure ≤ energy := by
    have hfull := superlevel_gap_measure measure value hvalue lower higher (hlower.trans hhigher)
      outer houter
    have hmeasure : secondMeasure ≤ (measure (outer ∩ {point | higher < value point})).toReal :=
      measureReal_mono (inter_subset_inter_left _ hnested)
    exact (mul_le_mul_of_nonneg_left hmeasure (sq_nonneg _)).trans hfull
  have hstep := subsolution_level_energy_step hregion graph hgraph coefficient flux forcing ellipticity
    coefficientBound hellipticity hcoefficientBound hcoercive hbound hflux hweak hforcingSix
    middle higher hhigher.le hcutoff outer innerSet houter hinner hsupport hcutoffBounds hcutoffOne
    gradientBound hgradientBound hgradient
  have hstep' : (∫ point in innerSet, max (value point - higher) 0 ^ 2 ∂measure) ≤
      (sobolev * (firstCoefficient + secondCoefficient)) *
        (gradientBound ^ 2 * energy + (eLpNorm forcing 6 measure).toReal ^ 2 *
          firstMeasure ^ (2 / 3 : ℝ)) * secondMeasure ^ (2 / 3 : ℝ) := by
    refine hstep.trans ?_
    change (sobolev * (firstCoefficient * gradientBound ^ 2 *
        (∫ point in outer, max (value point - middle) 0 ^ 2 ∂measure) +
        secondCoefficient * (eLpNorm forcing 6 measure).toReal ^ 2 * firstMeasure ^ (2 / 3 : ℝ))) *
        secondMeasure ^ (2 / 3 : ℝ) ≤ _
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    conv_rhs => rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hsobolev
    have hscaled := mul_le_mul_of_nonneg_left hmiddleEnergy
      (mul_nonneg hfirstCoefficient (sq_nonneg gradientBound))
    have hcrossFirst := mul_nonneg (mul_nonneg hsecondCoefficient (sq_nonneg gradientBound)) henergy
    have hcrossSecond : 0 ≤ firstCoefficient * (eLpNorm forcing 6 measure).toReal ^ 2 *
        firstMeasure ^ (2 / 3 : ℝ) := mul_nonneg (mul_nonneg hfirstCoefficient
      (sq_nonneg (eLpNorm forcing 6 measure).toReal))
      (Real.rpow_nonneg ENNReal.toReal_nonneg (2 / 3 : ℝ))
    nlinarith only [hscaled, hcrossFirst, hcrossSecond]
  exact intermediate_level_power_bound henergy
    (mul_nonneg hsobolev (add_nonneg hfirstCoefficient hsecondCoefficient)) ENNReal.toReal_nonneg
    hgradientBound ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (sub_pos.mpr hlower) (sub_pos.mpr (hlower.trans hhigher)) hfirstGap hsecondGap hstep'

theorem exists_uniform_subsolution_small_energy_essential_upper_bound
    {region : Set (EuclideanSpace ℝ (Fin 3))}
    (hregion : IsOpen region) [IsFiniteMeasure (volume.restrict region)]
    (ellipticity coefficientBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (center : EuclideanSpace ℝ (Fin 3)) (innerRadius outerRadius : ℝ)
    (hinnerRadius : 0 ≤ innerRadius) (hradii : innerRadius < outerRadius)
    (hball : ball center outerRadius ⊆ region) :
    ∃ threshold > (0 : ℝ), ∀ (coefficient : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      ∀ (graph : H1amb region), graph ∈ W12 region →
      ∀ (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict region)),
      (∀ᵐ point ∂volume.restrict region, ∀ vector,
        ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) →
      (∀ᵐ point ∂volume.restrict region, ‖coefficient point‖ ≤ coefficientBound) →
      (flux =ᵐ[volume.restrict region] fun point =>
        coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point) →
      (∀ test : H01 region,
        (∀ᵐ point ∂volume.restrict region, 0 ≤ (test : H1amb region) 0 point) →
        inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) ≤ 0) →
      MemLp forcing 6 (volume.restrict region) →
      (eLpNorm forcing 6 (volume.restrict region)).toReal ≤ 1 →
      ∀ base : ℝ,
        (∫ point in ball center outerRadius,
          max (graph 0 point - base) 0 ^ 2 ∂volume.restrict region) ≤ threshold →
        ∀ᵐ point ∂volume.restrict (ball center innerRadius), graph 0 point ≤ base + 1 := by
  obtain ⟨cutoffBound, hcutoffBound, hcutoffExists⟩ := exists_ball_test_gradient_bound
  let radiusGap := outerRadius - innerRadius
  have hradiusGap : 0 < radiusGap := sub_pos.mpr hradii
  let pdeConstant := 6 * (EllipticPdes.Embedding.sobolevConst 3 : ℝ) ^ 2 *
    ((2 / ellipticity * (4 * coefficientBound ^ 2 / ellipticity + 1) + 1) +
      (2 / ellipticity * (1 / ellipticity + 1)))
  have hpdeConstant : 0 ≤ pdeConstant := by dsimp only [pdeConstant]; positivity
  let constant := max 1 (pdeConstant * 16 * ((cutoffBound / radiusGap) ^ 2 + 4))
  have hconstantOne : 1 ≤ constant := le_max_left _ _
  have hconstant : 0 < constant := zero_lt_one.trans_le hconstantOne
  let threshold := constant ^ (-1 / (1 / 3 : ℝ)) * (16 : ℝ) ^ (-1 / (1 / 3 : ℝ) ^ 2)
  have hthreshold : 0 < threshold := mul_pos (Real.rpow_pos_of_pos hconstant _)
    (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨threshold, hthreshold, ?_⟩
  intro coefficient graph hgraph flux forcing hcoercive hbound hflux hweak hforcing hforcingBound base hinitial
  let radii := dyadicRadius innerRadius outerRadius
  let levels := dyadicLevel base
  let energy : ℕ → ℝ := fun index => ∫ point in ball center (radii index),
    max (graph 0 point - levels index) 0 ^ 2 ∂volume.restrict region
  have henergy : ∀ index, 0 ≤ energy index := fun index => integral_nonneg fun _ => sq_nonneg _
  have henergyInitial : energy 0 ≤ threshold := by
    simpa only [energy, radii, levels, dyadicRadius_zero, dyadicLevel_zero] using hinitial
  have hstep : ∀ index, energy index ≤ 1 → energy (index + 1) ≤
      constant * (16 : ℝ) ^ index * energy index ^ (1 + (1 / 3 : ℝ)) := by
    intro index hsmall
    have hradiusBounds := dyadicRadius_bounds hradii index
    have hnextBounds := dyadicRadius_bounds hradii (index + 1)
    have hradiusStep : radii (index + 1) < radii index := by
      have hgap := dyadicRadius_gap innerRadius outerRadius index
      have hpositive := mul_pos hradiusGap (dyadicTail_pos (index + 1))
      dsimp only [radiusGap] at hpositive
      dsimp only [radii]
      linarith
    obtain ⟨cutoff, hcutoff, hcutoffValues, hcutoffOne, hgradient⟩ :=
      hcutoffExists center (hinnerRadius.trans hnextBounds.1.le) hradiusStep
    have hcutoffRegion := hcutoff.mono ((ball_subset_ball hradiusBounds.2).trans hball)
    let lower := levels index
    let higher := levels (index + 1)
    let middle := (lower + higher) / 2
    have hlevels : lower < higher := dyadicLevel_lt base index
    have hfirst : lower < middle := by dsimp only [middle]; linarith
    have hsecond : middle < higher := by dsimp only [middle]; linarith
    have hgradientNonnegative : 0 ≤ cutoffBound / (radii index - radii (index + 1)) :=
      div_nonneg hcutoffBound (sub_pos.mpr hradiusStep).le
    have hrecurrence := subsolution_intermediate_level_energy_recurrence hregion graph hgraph coefficient
      flux forcing ellipticity coefficientBound hellipticity hcoefficientBound hcoercive hbound
      hflux hweak hforcing lower middle higher hfirst hsecond hcutoffRegion
      (ball center (radii index)) (ball center (radii (index + 1)))
      measurableSet_ball measurableSet_ball (ball_subset_ball hradiusStep.le) hcutoff.tsupport_subset
      hcutoffValues (fun point hpoint => hcutoffOne (ball_subset_closedBall hpoint))
      (cutoffBound / (radii index - radii (index + 1))) hgradientNonnegative hgradient
    have hfirstGap : middle - lower = dyadicTail (index + 1) / 2 := by
      have hgap := dyadicLevel_gap base index
      dsimp only [middle, lower, higher, levels]
      linarith
    have hsecondGap : higher - lower = dyadicTail (index + 1) := dyadicLevel_gap base index
    have hfirstSmall : middle - lower ≤ 1 := by
      rw [hfirstGap]
      linarith [dyadicTail_le_one (index + 1)]
    have hsecondSmall : higher - lower ≤ 1 := by
      rw [hsecondGap]
      exact dyadicTail_le_one _
    have hsmallRecurrence := level_recurrence_below_one (henergy index) hsmall hpdeConstant
      ENNReal.toReal_nonneg hforcingBound hgradientNonnegative (sub_pos.mpr hfirst) hfirstSmall
      (sub_pos.mpr hlevels) hsecondSmall hrecurrence
    have hradiusGapFormula : radii index - radii (index + 1) =
        radiusGap * dyadicTail (index + 1) := dyadicRadius_gap innerRadius outerRadius index
    rw [hfirstGap, hsecondGap, hradiusGapFormula,
      dyadic_energy_coefficient hradiusGap index] at hsmallRecurrence
    have hcoefficient : pdeConstant * 16 * ((cutoffBound / radiusGap) ^ 2 + 4) ≤ constant :=
      le_max_right _ _
    have hfinal := mul_le_mul_of_nonneg_right hcoefficient
      (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 16) index)
        (Real.rpow_nonneg (henergy index) (4 / 3 : ℝ)))
    change energy (index + 1) ≤ pdeConstant *
      (16 * ((cutoffBound / radiusGap) ^ 2 + 4) * (16 : ℝ) ^ index) *
        energy index ^ (4 / 3 : ℝ) at hsmallRecurrence
    have hresult : energy (index + 1) ≤ constant * (16 : ℝ) ^ index *
        energy index ^ (4 / 3 : ℝ) :=
      hsmallRecurrence.trans (by nlinarith only [hfinal])
    convert hresult using 1; norm_num
  have hiteration := conditional_geometric_superlinear_iteration henergy hconstant
    (by norm_num : (1 : ℝ) < 16) (by norm_num : (0 : ℝ) < 1 / 3)
    (dyadic_iteration_threshold_le_one hconstantOne) henergyInitial hstep
  have hpointwise := ae_le_of_vanishing_truncation_energy (graph 0) (Lp.memLp (graph 0))
    (fun index => ball center (radii index)) (ball center innerRadius) measurableSet_ball
    (fun index => ball_subset_ball (dyadicRadius_bounds hradii index).1.le)
    levels (base + 1) (dyadicLevel_le_limit base) hiteration.2
  rw [Measure.restrict_restrict_of_subset ((ball_subset_ball hradii.le).trans hball)] at hpointwise
  exact hpointwise


end

end JSPPenrose.DeGiorgi
