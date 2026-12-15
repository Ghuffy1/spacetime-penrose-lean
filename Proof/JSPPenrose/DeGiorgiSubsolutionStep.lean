module

public import JSPPenrose.DeGiorgiSubsolutionEnergy
public import JSPPenrose.DeGiorgiLevelStep

/-! Sobolev and level estimates for the actual nonnegative-test subsolution inequality. -/

@[expose] public section

namespace JSPPenrose.DeGiorgi

noncomputable section
open TopologicalSpace
open scoped ENNReal NNReal
local instance phaseCoercionDeGiorgiSubsolutionStep {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} : CoeFun (EllipticPdes.testFunctions Ω) (fun _ => EuclideanSpace ℝ (Fin d) → ℝ) := ⟨fun t => t.val⟩

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem exists_subsolution_truncated_six_energy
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
    (level : ℝ) {cutoff : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hcutoff : IsTestFn region cutoff) :
    ∃ test : H01 region,
      ((test : H1amb region) 0 : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict region]
        (fun point => cutoff point * max (graph 0 point - level) 0) ∧
      MemLp ((test : H1amb region) 0) 6 (volume.restrict region) ∧
      (eLpNorm ((test : H1amb region) 0) 6 (volume.restrict region)).toReal ^ 2 ≤
        6 * (EllipticPdes.Embedding.sobolevConst 3 : ℝ) ^ 2 *
          ((2 / ellipticity * (4 * coefficientBound ^ 2 / ellipticity + 1) + 1) *
            (∫ point in region, max (graph 0 point - level) 0 ^ 2 * ‖gradient cutoff point‖ ^ 2) +
          (2 / ellipticity * (1 / ellipticity + 1)) *
            (∫ point in region, cutoff point ^ 2 *
              (if level < graph 0 point then ‖forcing point‖ ^ 2 else 0))) := by
  obtain ⟨truncated, htruncated, hvalue, hgradient⟩ :=
    exists_local_positive_part hregion graph hgraph level
  let test : H01 region := ⟨cutoffMul hcutoff truncated,
    cutoffMul_mem_H01_of_mem_W12 hregion hcutoff htruncated⟩
  let rawGradient := vectorOfClasses (fun index => graph index.succ)
  let truncatedGradient := vectorOfClasses (fun index => truncated index.succ)
  let testGradient := vectorOfClasses (fun index => (test : H1amb region) index.succ)
  have htruncatedGradient : truncatedGradient =ᵐ[volume.restrict region]
      fun point => if level < graph 0 point then rawGradient point else 0 := by
    filter_upwards [vectorOfClasses_ae (fun index => truncated index.succ),
      vectorOfClasses_ae (fun index => graph index.succ), ae_all_iff.mpr hgradient]
      with point htrunc hraw hpart
    rw [htrunc, hraw]
    ext index
    change truncated index.succ point = _
    rw [hpart index]
    split_ifs <;> rfl
  have htestValue : ((test : H1amb region) 0 : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict region] fun point => cutoff point * max (graph 0 point - level) 0 := by
    filter_upwards [cutoffMul_zero_ae hcutoff truncated, hvalue] with point htest htruncated
    rw [htest, htruncated]
  refine ⟨test, htestValue, (h01_six_bound hregion.measurableSet test).1, ?_⟩
  have htestGradient := cutoff_gradient_ae hcutoff truncated
  have hgradientContinuous : Continuous (gradient cutoff) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
      (hcutoff.contDiff.continuous_fderiv (by simp))
  have hgradientCompact : HasCompactSupport (gradient cutoff) :=
    (hcutoff.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left
      (g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm) (map_zero _)
  obtain ⟨gradientBound, hgradientBound⟩ := hgradientCompact.exists_bound_of_continuous hgradientContinuous
  have hgradientMem : MemLp (gradient cutoff) ⊤ (volume.restrict region) :=
    memLp_top_of_bound hgradientContinuous.aestronglyMeasurable gradientBound
      (Eventually.of_forall hgradientBound)
  have hcutoffMem : MemLp cutoff ⊤ (volume.restrict region) :=
    memLp_top_of_bound hcutoff.continuous.aestronglyMeasurable hcutoff.supNorm
      (Eventually.of_forall fun point => by
        simpa only [Real.norm_eq_abs] using hcutoff.abs_le_supNorm point)
  have hfirst : MemLp (fun point => cutoff point • truncatedGradient point) 2
      (volume.restrict region) := hcutoffMem.smul (Lp.memLp truncatedGradient)
  have hsecond : MemLp (fun point => truncated 0 point • gradient cutoff point) 2
      (volume.restrict region) := (Lp.memLp (truncated 0)).smul hgradientMem
  have hfirstInt := (memLp_two_iff_integrable_sq_norm hfirst.aestronglyMeasurable).mp hfirst
  have hsecondInt := (memLp_two_iff_integrable_sq_norm hsecond.aestronglyMeasurable).mp hsecond
  have htestInt := (memLp_two_iff_integrable_sq_norm (Lp.memLp testGradient).aestronglyMeasurable).mp
    (Lp.memLp testGradient)
  have hgradientEnergy : (∫ point in region, ‖testGradient point‖ ^ 2) ≤
      2 * (∫ point in region, cutoff point ^ 2 * ‖truncatedGradient point‖ ^ 2) +
      2 * (∫ point in region, truncated 0 point ^ 2 * ‖gradient cutoff point‖ ^ 2) := by
    have hestimate := integral_mono_ae htestInt
      ((hfirstInt.const_mul 2).add (hsecondInt.const_mul 2)) (by
        filter_upwards [htestGradient] with point hpoint
        change testGradient point = _ at hpoint
        change ‖testGradient point‖ ^ 2 ≤
          2 * ‖cutoff point • truncatedGradient point‖ ^ 2 +
            2 * ‖truncated 0 point • gradient cutoff point‖ ^ 2
        rw [hpoint]
        have hnorm := norm_add_le (cutoff point • truncatedGradient point)
          (truncated 0 point • gradient cutoff point)
        have hsquare := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        nlinarith only [hsquare, sq_nonneg (‖cutoff point • truncatedGradient point‖ -
          ‖truncated 0 point • gradient cutoff point‖)])
    rw [integral_add' (hfirstInt.const_mul 2) (hsecondInt.const_mul 2)] at hestimate
    simpa only [integral_const_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hestimate
  have hfirstEqual : (∫ point in region, cutoff point ^ 2 * ‖truncatedGradient point‖ ^ 2) =
      ∫ point in region, cutoff point ^ 2 *
        (if level < graph 0 point then ‖rawGradient point‖ ^ 2 else 0) := by
    apply integral_congr_ae
    filter_upwards [htruncatedGradient] with point hpoint
    rw [hpoint]
    split_ifs <;> simp
  have hsecondEqual : (∫ point in region, truncated 0 point ^ 2 * ‖gradient cutoff point‖ ^ 2) =
      ∫ point in region, max (graph 0 point - level) 0 ^ 2 * ‖gradient cutoff point‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hvalue] with point hpoint
    rw [hpoint]
  rw [hfirstEqual, hsecondEqual] at hgradientEnergy
  have htruncationEnergy := subsolution_truncated_energy hregion graph hgraph coefficient flux forcing
    ellipticity coefficientBound hellipticity hcoefficientBound hcoercive hbound hflux hweak level hcutoff
  have hsobolev := h01_six_vector_gradient_bound hregion.measurableSet test
  have hscaled := mul_le_mul_of_nonneg_left htruncationEnergy
    (by positivity : 0 ≤ 2 / ellipticity)
  have hfactor : (2 / ellipticity) * (ellipticity / 2) = 1 := by
    field_simp [hellipticity.ne']
  rw [← mul_assoc, hfactor, one_mul] at hscaled
  have henergy := mul_le_mul_of_nonneg_left hgradientEnergy
    (by positivity : 0 ≤ 3 * (EllipticPdes.Embedding.sobolevConst 3 : ℝ) ^ 2)
  have hboundEnergy := mul_le_mul_of_nonneg_left hscaled
    (by positivity : 0 ≤ 6 * (EllipticPdes.Embedding.sobolevConst 3 : ℝ) ^ 2)
  nlinarith [hsobolev, henergy, hboundEnergy]

theorem subsolution_truncated_six_energy_on_set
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
        · rw [Set.indicator_of_mem (show point ∈ active from ⟨hpoint, habove⟩), ite_eq_left habove]
          have hsquare := (sq_le_sq₀ (hcutoffBounds point).1 zero_le_one).mpr
            (hcutoffBounds point).2
          nlinarith [sq_nonneg ‖forcing point‖]
        · rw [Set.indicator_of_notMem (show point ∉ active from fun h => habove h.2),
            ite_eq_right habove, mul_zero]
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
  obtain ⟨test, htest, htestSix, hestimate⟩ := exists_subsolution_truncated_six_energy hregion graph hgraph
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

theorem subsolution_level_energy_step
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
  obtain ⟨test, htest, htestSix, htestBound⟩ := subsolution_truncated_six_energy_on_set hregion graph hgraph
    coefficient flux forcing ellipticity coefficientBound hellipticity hcoefficientBound
    hcoercive hbound hflux hweak hforcingSix level hcutoff outer houter hsupport
    hcutoffBounds gradientBound hgradientBound hgradient
  have hlevel := truncated_integral_le_cutoff_six (volume.restrict region) (graph 0) cutoff
    ((test : H1amb region) 0) level higher hlevels innerSet hinner hcutoffOne htest htestSix
    (Lp.memLp (graph 0)) (Lp.stronglyMeasurable (graph 0)).measurable
  exact hlevel.trans (mul_le_mul_of_nonneg_right htestBound (by positivity))

end

end JSPPenrose.DeGiorgi
