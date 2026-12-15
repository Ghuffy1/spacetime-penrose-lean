module

public import JSPPenrose.MorreyDirichletTruncation
public import JSPPenrose.PowerTailLevelBound
public import JSPPenrose.StampacchiaEnergyAlgebra
public import JSPPenrose.WeightedH01Source

/-! The weighted Sobolev inequality yields a superlinear distribution bound for the actual corrector. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set EllipticPdes
open scoped Topology ENNReal RealInnerProductSpace

theorem dirichlet_superlevel_bound
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hregion : IsOpen region)
    (coefficient : EuclideanSpace ℝ (Fin dimension) →
      EuclideanSpace ℝ (Fin dimension) →L[ℝ] EuclideanSpace ℝ (Fin dimension))
    (hmeasurable : AEStronglyMeasurable coefficient (volume.restrict region))
    (coefficientBound : ℝ)
    (hcoefficientBound : ∀ᵐ point ∂volume.restrict region, ‖coefficient point‖ ≤ coefficientBound)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ᵐ point ∂volume.restrict region,
      ∀ vector : EuclideanSpace ℝ (Fin dimension), ellipticity * ‖vector‖ ^ (2 : ℕ) ≤
        inner ℝ (coefficient point vector) vector)
    (measure : Measure (EuclideanSpace ℝ (Fin dimension))) [IsFiniteMeasure measure]
    (habsolutelyContinuous : measure ≪ volume.restrict region)
    (traceConstant : ℝ) (htraceConstant : 0 ≤ traceConstant)
    (htrace : ∀ function : H1Graph.H01 volume region,
      (∫⁻ point, ENNReal.ofReal (H1Graph.fnL function.val point ^ (2 : ℕ)) ∂measure) ≤
        ENNReal.ofReal (traceConstant * ‖function.val‖ ^ (2 : ℕ)))
    (sobolevConstant power : ℝ) (hsobolevConstant : 0 < sobolevConstant) (hpower : 2 < power)
    (hsobolev : ∀ function : H1Graph.H01 volume region,
      (∫⁻ point, ENNReal.ofReal (‖H1Graph.fnL function.val point‖ ^ power) ∂measure) ≤
        ENNReal.ofReal (sobolevConstant * ‖H1Graph.gradL function.val‖ ^ power))
    (function : H1Graph.H01 volume region)
    (hequation : ∀ test : H1Graph.H01 volume region,
      (∫ point in region, inner ℝ (coefficient point (H1Graph.gradL function.val point))
        (H1Graph.gradL test.val point)) = ∫ point, H1Graph.fnL test.val point ∂measure)
    (lower upper : ℝ) (hlower : 0 ≤ lower) (hlevels : lower < upper) :
    measure.real {point | upper < H1Graph.fnL function.val point} ≤
      ((sobolevConstant ^ (2 / power) / ellipticity) ^ power) *
        (upper - lower) ^ (-power) *
          (measure.real {point | lower < H1Graph.fnL function.val point}) ^ (power - 1) := by
  obtain ⟨truncation, hvalueVolume, hvalue, hgradient, henergy⟩ :=
    dirichlet_upper_truncation_energy hregion coefficient hmeasurable coefficientBound
      hcoefficientBound ellipticity hcoercive measure habsolutelyContinuous function hequation lower hlower
  let value := fun point => H1Graph.fnL truncation.val point
  let support := {point | lower < H1Graph.fnL function.val point}
  let moment := ∫⁻ point, ENNReal.ofReal (‖value point‖ ^ power) ∂measure
  have hvalueMeasurable : Measurable value := (Lp.stronglyMeasurable _).measurable
  have hsupport : MeasurableSet support := measurableSet_lt measurable_const (Lp.stronglyMeasurable _).measurable
  have hnonnegative : ∀ᵐ point ∂measure, 0 ≤ value point := by
    filter_upwards [hvalue] with point hpoint
    change value point = _ at hpoint
    rw [hpoint]
    exact le_max_right _ _
  have hzero : ∀ᵐ point ∂measure, point ∉ support → value point = 0 := by
    filter_upwards [hvalue] with point hpoint
    intro hp
    change value point = _ at hpoint
    rw [hpoint]
    exact max_eq_right (sub_nonpos.mpr (not_lt.mp hp))
  have hsobo := hsobolev truncation
  have hmomentFinite : moment ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsobo
  have hmomentReal : moment.toReal ≤ sobolevConstant * ‖H1Graph.gradL truncation.val‖ ^ power :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hsobo
  have hvalueIntegral : Integrable value measure :=
    MemLp.integrable (by norm_num)
      (WeightedH01Source.memLp_of_trace_bound measure habsolutelyContinuous traceConstant
        htraceConstant htrace truncation)
  have hrawMoment : (∫⁻ point, ENNReal.ofReal (value point ^ power) ∂measure) = moment := by
    apply lintegral_congr_ae
    filter_upwards [hnonnegative] with point hp
    rw [Real.norm_of_nonneg hp]
  have hholder := lintegral_real_le_power_moment_times_support measure value hvalueMeasurable
    hnonnegative hvalueIntegral power (by linarith) (hrawMoment.symm ▸ hmomentFinite)
    support hsupport hzero
  rw [hrawMoment] at hholder
  have hmomentBound := power_moment_bound_of_truncation_energy moment.toReal
    ‖H1Graph.gradL truncation.val‖ (measure.real support) sobolevConstant ellipticity power
    ENNReal.toReal_nonneg (norm_nonneg _) measureReal_nonneg hsobolevConstant hellipticity
    (by linarith) hmomentReal (henergy.trans hholder)
  have hhighSubset : {point | upper < H1Graph.fnL function.val point} ⊆
      {point | ENNReal.ofReal (upper - lower) ≤ ENNReal.ofReal (value point)} ∪
        {point | value point ≠ max (H1Graph.fnL function.val point - lower) 0} := by
    intro point hp
    by_cases hequal : value point = max (H1Graph.fnL function.val point - lower) 0
    · apply Or.inl
      change upper < H1Graph.fnL function.val point at hp
      change ENNReal.ofReal (upper - lower) ≤ ENNReal.ofReal (value point)
      rw [hequal, max_eq_left (by linarith : 0 ≤ H1Graph.fnL function.val point - lower)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · exact Or.inr hequal
  have hexception : measure {point | value point ≠ max (H1Graph.fnL function.val point - lower) 0} = 0 := by
    exact ae_iff.mp hvalue
  have hmarkov := measure_level_le_power_moment measure
    (fun point => ENNReal.ofReal (value point)) hvalueMeasurable.ennreal_ofReal.aemeasurable
    (upper - lower) power (sub_pos.mpr hlevels) (by linarith)
  have hpowerMoment : (∫⁻ point, (ENNReal.ofReal (value point)) ^ power ∂measure) = moment := by
    apply lintegral_congr_ae
    filter_upwards [hnonnegative] with point hp
    rw [ENNReal.ofReal_rpow_of_nonneg hp (by linarith), Real.norm_of_nonneg hp]
  rw [hpowerMoment] at hmarkov
  have hmeasure : measure {point | upper < H1Graph.fnL function.val point} ≤
      moment / ENNReal.ofReal ((upper - lower) ^ power) :=
    (measure_mono hhighSubset).trans ((measure_union_le _ _).trans (by
      simpa only [hexception, add_zero] using hmarkov))
  have hdenominator : 0 < (upper - lower) ^ power := Real.rpow_pos_of_pos (sub_pos.mpr hlevels) _
  have hquotientFinite : moment / ENNReal.ofReal ((upper - lower) ^ power) ≠ ∞ :=
    ENNReal.div_ne_top hmomentFinite (ENNReal.ofReal_pos.mpr hdenominator).ne'
  have hreal := ENNReal.toReal_mono hquotientFinite hmeasure
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hdenominator.le] at hreal
  apply hreal.trans
  have hscaled := div_le_div_of_nonneg_right hmomentBound hdenominator.le
  calc
    _ ≤ _ := hscaled
    _ = _ := by
      rw [Real.rpow_neg (sub_pos.mpr hlevels).le]
      ring

end

end JSPPenrose
