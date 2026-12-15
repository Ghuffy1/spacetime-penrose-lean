module

public import JSPPenrose.DeGiorgiLevelStep
public import JSPPenrose.DeGiorgiIteration

/-!
The intermediate level controls both active-set measures by the
previous L2 energy. This yields a superlinear recurrence even for
L6 divergence forcing, without assuming an essential bound.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem intermediate_level_power_bound
    {energy coefficient forcingNorm gradientBound firstMeasure secondMeasure result : ℝ}
    {firstGap secondGap : ℝ}
    (henergy : 0 ≤ energy) (hcoefficient : 0 ≤ coefficient)
    (hforcingNorm : 0 ≤ forcingNorm) (hgradientBound : 0 ≤ gradientBound)
    (hfirstMeasure : 0 ≤ firstMeasure) (hsecondMeasure : 0 ≤ secondMeasure)
    (hfirstGap : 0 < firstGap) (hsecondGap : 0 < secondGap)
    (hfirst : firstGap ^ 2 * firstMeasure ≤ energy)
    (hsecond : secondGap ^ 2 * secondMeasure ≤ energy)
    (hresult : result ≤ coefficient *
      (gradientBound ^ 2 * energy + forcingNorm ^ 2 * firstMeasure ^ (2 / 3 : ℝ)) *
        secondMeasure ^ (2 / 3 : ℝ)) :
    result ≤ coefficient *
      (gradientBound ^ 2 / (secondGap ^ 2) ^ (2 / 3 : ℝ) * energy ^ (5 / 3 : ℝ) +
        forcingNorm ^ 2 /
          ((firstGap ^ 2) ^ (2 / 3 : ℝ) * (secondGap ^ 2) ^ (2 / 3 : ℝ)) *
            energy ^ (4 / 3 : ℝ)) := by
  have hfirstBound : firstMeasure ≤ energy / firstGap ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hfirstGap)).mpr (by nlinarith only [hfirst])
  have hsecondBound : secondMeasure ≤ energy / secondGap ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hsecondGap)).mpr (by nlinarith only [hsecond])
  have hfirstPower := Real.rpow_le_rpow hfirstMeasure hfirstBound (by norm_num : 0 ≤ (2 / 3 : ℝ))
  have hsecondPower := Real.rpow_le_rpow hsecondMeasure hsecondBound (by norm_num : 0 ≤ (2 / 3 : ℝ))
  have hbound : coefficient *
      (gradientBound ^ 2 * energy + forcingNorm ^ 2 * firstMeasure ^ (2 / 3 : ℝ)) *
        secondMeasure ^ (2 / 3 : ℝ) ≤ coefficient *
      (gradientBound ^ 2 * energy + forcingNorm ^ 2 * (energy / firstGap ^ 2) ^ (2 / 3 : ℝ)) *
        (energy / secondGap ^ 2) ^ (2 / 3 : ℝ) := by
    calc
      _ ≤ coefficient *
          (gradientBound ^ 2 * energy + forcingNorm ^ 2 * (energy / firstGap ^ 2) ^ (2 / 3 : ℝ)) *
            secondMeasure ^ (2 / 3 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hsecondMeasure _)
        apply mul_le_mul_of_nonneg_left _ hcoefficient
        exact add_le_add_right (mul_le_mul_of_nonneg_left hfirstPower (sq_nonneg forcingNorm)) _
      _ ≤ _ := mul_le_mul_of_nonneg_left hsecondPower (by positivity)
  have henergyFirst : energy * energy ^ (2 / 3 : ℝ) = energy ^ (5 / 3 : ℝ) := by
    rw [← Real.rpow_one_add' henergy (by norm_num : (1 : ℝ) + 2 / 3 ≠ 0)]
    norm_num
  have henergySecond : energy ^ (2 / 3 : ℝ) * energy ^ (2 / 3 : ℝ) = energy ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_add_of_nonneg henergy (by norm_num : 0 ≤ (2 / 3 : ℝ))
      (by norm_num : 0 ≤ (2 / 3 : ℝ))]
    norm_num
  refine (hresult.trans hbound).trans_eq ?_
  rw [Real.div_rpow henergy (sq_nonneg _), Real.div_rpow henergy (sq_nonneg _)]
  calc
    _ = coefficient *
        (gradientBound ^ 2 / (secondGap ^ 2) ^ (2 / 3 : ℝ) *
          (energy * energy ^ (2 / 3 : ℝ)) + forcingNorm ^ 2 /
            ((firstGap ^ 2) ^ (2 / 3 : ℝ) * (secondGap ^ 2) ^ (2 / 3 : ℝ)) *
              (energy ^ (2 / 3 : ℝ) * energy ^ (2 / 3 : ℝ))) := by ring
    _ = _ := by rw [henergyFirst, henergySecond]

theorem intermediate_level_energy_recurrence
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
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0)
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
  have hstep := level_energy_step hregion graph hgraph coefficient flux forcing ellipticity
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

end

end JSPPenrose.DeGiorgi
