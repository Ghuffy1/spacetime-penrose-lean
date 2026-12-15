module

public import JSPPenrose.DeGiorgiSobolevEnergy

/-!
The level-and-domain step obtained from the measurable-coefficient
truncation energy. The forcing is controlled in L6 in dimension three.
-/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem integral_sq_eq_squared_eLpNorm
    {X : Type*} [MeasurableSpace X] {measure : Measure X}
    {function : X → ℝ} (hfunction : MemLp function 2 measure) :
    (∫ point, function point ^ 2 ∂measure) = (eLpNorm function 2 measure).toReal ^ 2 := by
  rw [← Lp.norm_toLp function hfunction, L2.norm_sq_eq_integral_sq]
  apply integral_congr_ae
  filter_upwards [hfunction.coeFn_toLp] with point hpoint
  rw [hpoint]

theorem truncated_integral_le_cutoff_six
    {X : Type*} [MeasurableSpace X] (measure : Measure X) [IsFiniteMeasure measure]
    (function cutoff test : X → ℝ) (level higher : ℝ) (hlevels : level ≤ higher)
    (inner : Set X) (hinner : MeasurableSet inner)
    (hcutoff : EqOn cutoff (fun _ => 1) inner)
    (htest : test =ᵐ[measure] fun point => cutoff point * max (function point - level) 0)
    (htestSix : MemLp test 6 measure) (hfunction : MemLp function 2 measure)
    (hmeasurable : Measurable function) :
    (∫ point in inner, max (function point - higher) 0 ^ 2 ∂measure) ≤
      (eLpNorm test 6 measure).toReal ^ 2 *
        (measure (inner ∩ {point | higher < function point})).toReal ^ (2 / 3 : ℝ) := by
  classical
  let active := inner ∩ {point | higher < function point}
  have hsuper : MeasurableSet {point | higher < function point} :=
    measurableSet_lt measurable_const hmeasurable
  have hactive : MeasurableSet active := hinner.inter hsuper
  have htruncated : MemLp (fun point => max (function point - higher) 0) 2 measure :=
    (hfunction.sub (memLp_const higher)).pos_part
  have htestTwo : MemLp test 2 measure := htestSix.mono_exponent (by norm_num)
  have htestActive := htestTwo.mono_measure (Measure.restrict_le_self (s := active))
  have hpointwise : ∀ᵐ point ∂measure.restrict active,
      ‖max (function point - higher) 0‖ ≤ ‖test point‖ := by
    filter_upwards [ae_restrict_of_ae htest,
      ae_restrict_mem hactive] with point hvalue hpoint
    rw [hvalue, hcutoff hpoint.1, one_mul]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (le_max_right (function point - higher) (0 : ℝ)),
      abs_of_nonneg (le_max_right (function point - level) (0 : ℝ))]
    exact max_le_max (sub_le_sub_left hlevels (function point)) le_rfl
  have hnorm : eLpNorm (fun point => max (function point - higher) 0) 2 (measure.restrict active) ≤
      eLpNorm test 2 (measure.restrict active) := eLpNorm_mono_ae
    (htruncated.mono_measure (Measure.restrict_le_self (s := active))).aestronglyMeasurable
    hpointwise
  have hreal := ENNReal.toReal_mono htestActive.eLpNorm_ne_top hnorm
  have hsquare := (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mpr hreal
  have hsupport : (∫ point in inner, max (function point - higher) 0 ^ 2 ∂measure) =
      ∫ point in active, max (function point - higher) 0 ^ 2 ∂measure := by
    calc
      _ = ∫ point in inner, {other | higher < function other}.indicator
          (fun other => max (function other - higher) 0 ^ 2) point ∂measure := by
        apply integral_congr_ae
        filter_upwards [] with point
        by_cases habove : higher < function point
        · rw [Set.indicator_of_mem habove]
        · rw [Set.indicator_of_notMem habove, max_eq_right (by linarith), zero_pow (by decide)]
      _ = _ := by
        simpa only [active, Measure.restrict_restrict hsuper, inter_comm] using
          (integral_indicator (μ := measure.restrict inner)
            (f := fun point => max (function point - higher) 0 ^ 2) hsuper)
  rw [hsupport, integral_sq_eq_squared_eLpNorm
    (htruncated.mono_measure (Measure.restrict_le_self (s := active)))]
  exact hsquare.trans (squared_integral_le_six_measure measure test htestSix active)

theorem truncated_six_energy_on_set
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
    (level : ℝ) {cutoff : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hcutoff : IsTestFn region cutoff)
    (outer : Set (EuclideanSpace ℝ (Fin 3))) (houter : MeasurableSet outer)
    (hsupport : tsupport cutoff ⊆ outer)
    (hcutoffBounds : ∀ point, 0 ≤ cutoff point ∧ cutoff point ≤ 1)
    (gradientBound : ℝ) (hgradientBound : 0 ≤ gradientBound)
    (hgradient : ∀ point, ‖gradient cutoff point‖ ≤ gradientBound) :
    ∃ test : H01 region,
      ((test : H1amb region) 0 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict region]
        (fun point => cutoff point * max (graph 0 point - level) 0) ∧
      MemLp ((test : H1amb region) 0) 6 (volume.restrict region) ∧
      (eLpNorm ((test : H1amb region) 0) 6 (volume.restrict region)).toReal ^ 2 ≤
        6 * (EllipticPdes.Embedding.sobolevConst 3 : ℝ) ^ 2 *
          ((2 / ellipticity * (4 * coefficientBound ^ 2 / ellipticity + 1) + 1) *
            gradientBound ^ 2 *
              (∫ point in outer, max (graph 0 point - level) 0 ^ 2 ∂volume.restrict region) +
          (2 / ellipticity * (1 / ellipticity + 1)) *
            (eLpNorm forcing 6 (volume.restrict region)).toReal ^ 2 *
              ((volume.restrict region) (outer ∩ {point | level < graph 0 point})).toReal ^
                (2 / 3 : ℝ)) := by
  classical
  let measure := volume.restrict region
  let value : EuclideanSpace ℝ (Fin 3) → ℝ := graph 0
  have hvalue : MemLp value 2 measure := Lp.memLp (graph 0)
  have hmeasurable : Measurable value := (Lp.stronglyMeasurable (graph 0)).measurable
  let active := outer ∩ {point | level < value point}
  have hactive : MeasurableSet active := houter.inter (measurableSet_lt measurable_const hmeasurable)
  have htruncated : MemLp (fun point => max (value point - level) 0) 2 measure :=
    (hvalue.sub (memLp_const level)).pos_part
  have hvalueIntegral := htruncated.integrable_sq
  have hfirst : (∫ point, max (value point - level) 0 ^ 2 *
        ‖gradient cutoff point‖ ^ 2 ∂measure) ≤
      gradientBound ^ 2 * (∫ point in outer, max (value point - level) 0 ^ 2 ∂measure) := by
    rw [← integral_indicator houter, ← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun point => by positivity)
      ((hvalueIntegral.indicator houter).const_mul (gradientBound ^ 2))
    filter_upwards [] with point
    by_cases hpoint : point ∈ outer
    · rw [Set.indicator_of_mem hpoint]
      have hsquare := (sq_le_sq₀ (norm_nonneg _) hgradientBound).mpr (hgradient point)
      nlinarith [sq_nonneg (max (value point - level) 0)]
    · have hzero : gradient cutoff point = 0 := by
        rw [gradient, show fderiv ℝ cutoff point = 0 from
          image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsupport (tsupport_fderiv_subset ℝ h))),
          map_zero]
      rw [hzero, norm_zero, zero_pow (by decide), mul_zero,
        Set.indicator_of_notMem hpoint, mul_zero]
  have hforcingNorm : MemLp (fun point => ‖forcing point‖) 6 measure := hforcingSix.norm
  have hsecond : (∫ point, cutoff point ^ 2 *
        (if level < value point then ‖forcing point‖ ^ 2 else 0) ∂measure) ≤
      (eLpNorm forcing 6 measure).toReal ^ 2 * (measure active).toReal ^ (2 / 3 : ℝ) := by
    have hlocal : (∫ point, cutoff point ^ 2 *
          (if level < value point then ‖forcing point‖ ^ 2 else 0) ∂measure) ≤
        ∫ point in active, ‖forcing point‖ ^ 2 ∂measure := by
      rw [← integral_indicator hactive]
      have hforceInt := (Lp.memLp forcing).norm.integrable_sq
      apply integral_mono_of_nonneg (Eventually.of_forall fun point => by
        split_ifs <;> positivity) (hforceInt.indicator hactive)
      filter_upwards [] with point
      by_cases hpoint : point ∈ outer
      · by_cases habove : level < value point
        · rw [Set.indicator_of_mem (show point ∈ active from ⟨hpoint, habove⟩), if_pos habove]
          have hsquare := (sq_le_sq₀ (hcutoffBounds point).1 zero_le_one).mpr
            (hcutoffBounds point).2
          nlinarith [sq_nonneg ‖forcing point‖]
        · rw [Set.indicator_of_notMem (show point ∉ active from fun h => habove h.2),
            if_neg habove, mul_zero]
      · have hzero : cutoff point = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsupport h))
        rw [hzero, zero_pow (by decide), zero_mul,
          Set.indicator_of_notMem (show point ∉ active from fun h => hpoint h.1)]
    have hholder := squared_integral_le_six_measure measure (fun point => ‖forcing point‖)
      hforcingNorm active
    rw [← integral_sq_eq_squared_eLpNorm
      ((Lp.memLp forcing).norm.mono_measure (Measure.restrict_le_self (s := active))),
      eLpNorm_norm _ (Lp.aestronglyMeasurable forcing)] at hholder
    exact hlocal.trans hholder
  obtain ⟨test, htest, htestSix, hestimate⟩ := exists_truncated_six_energy hregion graph hgraph
    coefficient flux forcing ellipticity coefficientBound hellipticity hcoefficientBound
    hcoercive hbound hflux hweak level hcutoff
  refine ⟨test, htest, htestSix, hestimate.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hfirstScaled := mul_le_mul_of_nonneg_left hfirst
    (by positivity : 0 ≤ 2 / ellipticity * (4 * coefficientBound ^ 2 / ellipticity + 1) + 1)
  have hsecondScaled := mul_le_mul_of_nonneg_left hsecond
    (by positivity : 0 ≤ 2 / ellipticity * (1 / ellipticity + 1))
  dsimp only [measure, value, active] at hfirstScaled hsecondScaled
  nlinarith only [hfirstScaled, hsecondScaled]

theorem level_energy_step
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
    (level higher : ℝ) (hlevels : level ≤ higher)
    {cutoff : EuclideanSpace ℝ (Fin 3) → ℝ} (hcutoff : IsTestFn region cutoff)
    (outer innerSet : Set (EuclideanSpace ℝ (Fin 3)))
    (houter : MeasurableSet outer) (hinner : MeasurableSet innerSet)
    (hsupport : tsupport cutoff ⊆ outer)
    (hcutoffBounds : ∀ point, 0 ≤ cutoff point ∧ cutoff point ≤ 1)
    (hcutoffOne : EqOn cutoff (fun _ => 1) innerSet)
    (gradientBound : ℝ) (hgradientBound : 0 ≤ gradientBound)
    (hgradient : ∀ point, ‖gradient cutoff point‖ ≤ gradientBound) :
    (∫ point in innerSet, max (graph 0 point - higher) 0 ^ 2 ∂volume.restrict region) ≤
      (6 * (EllipticPdes.Embedding.sobolevConst 3 : ℝ) ^ 2 *
        ((2 / ellipticity * (4 * coefficientBound ^ 2 / ellipticity + 1) + 1) *
          gradientBound ^ 2 *
            (∫ point in outer, max (graph 0 point - level) 0 ^ 2 ∂volume.restrict region) +
        (2 / ellipticity * (1 / ellipticity + 1)) *
          (eLpNorm forcing 6 (volume.restrict region)).toReal ^ 2 *
            ((volume.restrict region) (outer ∩ {point | level < graph 0 point})).toReal ^
              (2 / 3 : ℝ))) *
      ((volume.restrict region) (innerSet ∩ {point | higher < graph 0 point})).toReal ^
        (2 / 3 : ℝ) := by
  obtain ⟨test, htest, htestSix, htestBound⟩ := truncated_six_energy_on_set hregion graph hgraph
    coefficient flux forcing ellipticity coefficientBound hellipticity hcoefficientBound
    hcoercive hbound hflux hweak hforcingSix level hcutoff outer houter hsupport
    hcutoffBounds gradientBound hgradientBound hgradient
  have hlevel := truncated_integral_le_cutoff_six (volume.restrict region) (graph 0) cutoff
    ((test : H1amb region) 0) level higher hlevels innerSet hinner hcutoffOne htest htestSix
    (Lp.memLp (graph 0)) (Lp.stronglyMeasurable (graph 0)).measurable
  exact hlevel.trans (mul_le_mul_of_nonneg_right htestBound (by positivity))

end

end JSPPenrose.DeGiorgi
