module

public import JSPPenrose.FrobeniusHessian
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Higher moments give quantitative absolute continuity of Hessian energy. -/

@[expose] public section

noncomputable section

namespace JSPPenrose.HigherMoment

open Filter MeasureTheory Set
open scoped ENNReal Topology

theorem moment_le_of_raised_envelope
    {X : Type*} [MeasurableSpace X] (measure : Measure X)
    (function : X → ℝ) (hnonnegative : ∀ point, 0 ≤ function point)
    (constant increment bound : ℝ) (hconstant : 0 ≤ constant) (hincrement : 0 < increment)
    (hmoment : (∫⁻ point,
      ENNReal.ofReal (((function point + constant) ^ (6 / 5 : ℝ)) ^
        ((5 / 3 : ℝ) + increment)) ∂measure) ≤ ENNReal.ofReal bound) :
    (∫⁻ point, ENNReal.ofReal (function point ^ (2 + (6 / 5 : ℝ) * increment))
      ∂measure) ≤ ENNReal.ofReal bound := by
  have hpower : (6 / 5 : ℝ) * ((5 / 3 : ℝ) + increment) = 2 + (6 / 5 : ℝ) * increment := by
    ring
  apply le_trans (lintegral_mono fun point => ?_) hmoment
  rw [← Real.rpow_mul (add_nonneg (hnonnegative point) hconstant), hpower]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hnonnegative point)
    (le_add_of_nonneg_right hconstant) (by positivity))

theorem integral_sq_le_moment_mul_measure
    {X : Type*} [MeasurableSpace X] (measure : Measure X)
    (function : X → ℝ) (hmeasurable : Measurable function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (power bound : ℝ) (hpower : 2 < power) (hbound : 0 ≤ bound)
    (hmoment : (∫⁻ point, ENNReal.ofReal (function point ^ power) ∂measure) ≤
      ENNReal.ofReal bound)
    (region : Set X) (hregionFinite : measure region ≠ ∞) :
    (∫ point in region, function point ^ (2 : ℕ) ∂measure) ≤
      bound ^ (2 / power) * (measure.real region) ^ (1 - 2 / power) := by
  have hpowerPositive : 0 < power := lt_trans (by norm_num) hpower
  have htheta : 0 < 2 / power := div_pos (by norm_num) hpowerPositive
  have hthetaSmall : 2 / power < 1 := (div_lt_one hpowerPositive).mpr hpower
  have heta : 0 < 1 - 2 / power := sub_pos.mpr hthetaSmall
  have hholder := ENNReal.lintegral_mul_norm_pow_le
    (μ := measure.restrict region)
    (hmeasurable.pow_const power).ennreal_ofReal.aemeasurable
    (measurable_const.aemeasurable : AEMeasurable (fun _ : X => (1 : ℝ≥0∞))
      (measure.restrict region))
    htheta.le heta.le (by ring : 2 / power + (1 - 2 / power) = 1)
  have hpoint (point : X) : ENNReal.ofReal (function point ^ power) ^ (2 / power) =
      ENNReal.ofReal (function point ^ (2 : ℕ)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hnonnegative point) _) htheta.le,
      ← Real.rpow_mul (hnonnegative point)]
    have hexponent : power * (2 / power) = 2 := by field_simp [hpowerPositive.ne']
    rw [hexponent, Real.rpow_two]
  have hlocal : (∫⁻ point in region, ENNReal.ofReal (function point ^ power) ∂measure) ≤
      ENNReal.ofReal bound := (setLIntegral_le_lintegral _ _).trans hmoment
  have henergy : (∫⁻ point in region, ENNReal.ofReal (function point ^ (2 : ℕ)) ∂measure) ≤
      ENNReal.ofReal bound ^ (2 / power) * (measure region) ^ (1 - 2 / power) := by
    have hfirst : (∫⁻ point in region, ENNReal.ofReal (function point ^ (2 : ℕ)) ∂measure) ≤
        (∫⁻ point in region, ENNReal.ofReal (function point ^ power) ∂measure) ^ (2 / power) *
          (measure region) ^ (1 - 2 / power) := by
      simpa only [hpoint, ENNReal.one_rpow, mul_one, lintegral_const,
        Measure.restrict_apply_univ, one_mul] using hholder
    exact hfirst.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hlocal htheta.le) _)
  have hrightFinite : ENNReal.ofReal bound ^ (2 / power) *
      (measure region) ^ (1 - 2 / power) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg htheta.le ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg heta.le hregionFinite)
  have hreal := ENNReal.toReal_mono hrightFinite henergy
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hbound] at hreal
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun point => sq_nonneg (function point))
    ((hmeasurable.pow_const (2 : ℕ)).aestronglyMeasurable)]
  exact hreal

theorem exists_uniform_small_set_energy_threshold
    (power bound tolerance : ℝ) (hpower : 2 < power) (hbound : 0 ≤ bound)
    (htolerance : 0 < tolerance) :
    ∃ threshold : ℝ, 0 < threshold ∧
      ∀ {X Index : Type*} [MeasurableSpace X] (measure : Measure X)
        (function : Index → X → ℝ),
        (∀ index, Measurable (function index)) →
        (∀ index point, 0 ≤ function index point) →
        (∀ index, (∫⁻ point, ENNReal.ofReal (function index point ^ power) ∂measure) ≤
          ENNReal.ofReal bound) →
        ∀ index region, measure region ≠ ∞ → measure.real region ≤ threshold →
          (∫ point in region, function index point ^ (2 : ℕ) ∂measure) < tolerance := by
  have hpowerPositive : 0 < power := lt_trans (by norm_num) hpower
  have heta : 0 < 1 - 2 / power := sub_pos.mpr ((div_lt_one hpowerPositive).mpr hpower)
  have hlimit : Tendsto (fun mass : ℝ => bound ^ (2 / power) * mass ^ (1 - 2 / power))
      (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow heta.ne', mul_zero] using
      (tendsto_const_nhds (x := bound ^ (2 / power))).mul
        ((Real.continuous_rpow_const heta.le).tendsto (0 : ℝ))
  obtain ⟨distance, hdistance, hlocal⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hlimit.eventually (eventually_lt_nhds htolerance))
  refine ⟨distance / 2, half_pos hdistance, ?_⟩
  intro X Index _ measure function hmeasurable hnonnegative hmoment index region hfinite hsmall
  apply (integral_sq_le_moment_mul_measure measure (function index) (hmeasurable index)
    (hnonnegative index) power bound hpower hbound (hmoment index) region hfinite).trans_lt
  apply hlocal (measure.real region)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hsmall.trans_lt (half_lt_self hdistance)

theorem squared_integrals_tendsto_zero_of_small_sets
    {X : Type*} [MeasurableSpace X] (measure : Measure X)
    (function : ℕ → X → ℝ) (hmeasurable : ∀ index, Measurable (function index))
    (hnonnegative : ∀ index point, 0 ≤ function index point)
    (power bound : ℝ) (hpower : 2 < power) (hbound : 0 ≤ bound)
    (hmoment : ∀ index,
      (∫⁻ point, ENNReal.ofReal (function index point ^ power) ∂measure) ≤ ENNReal.ofReal bound)
    (region : ℕ → Set X) (hfinite : ∀ index, measure (region index) ≠ ∞)
    (hsmall : Tendsto (fun index => measure.real (region index)) atTop (𝓝 0)) :
    Tendsto (fun index => ∫ point in region index, function index point ^ (2 : ℕ) ∂measure)
      atTop (𝓝 0) := by
  have hpowerPositive : 0 < power := lt_trans (by norm_num) hpower
  have heta : 0 < 1 - 2 / power := sub_pos.mpr ((div_lt_one hpowerPositive).mpr hpower)
  have hright : Tendsto (fun index =>
      bound ^ (2 / power) * (measure.real (region index)) ^ (1 - 2 / power)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow heta.ne', mul_zero] using
      (hsmall.rpow_const (Or.inr heta.le)).const_mul (bound ^ (2 / power))
  exact squeeze_zero
    (fun index => integral_nonneg fun point => sq_nonneg _)
    (fun index => integral_sq_le_moment_mul_measure measure (function index) (hmeasurable index)
      (hnonnegative index) power bound hpower hbound (hmoment index) (region index) (hfinite index))
    hright

end JSPPenrose.HigherMoment

namespace JSPPenrose.CompactFlatHessian

open Filter MeasureTheory Set
open scoped ENNReal Topology

theorem hessian_energy_small_set_bound_of_raised_moment
    (function : SpatialPoint → ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) function)
    (region : Set SpatialPoint) (hregionFinite : volume region ≠ ∞)
    (constant increment bound : ℝ) (hconstant : 0 ≤ constant)
    (hincrement : 0 < increment) (hbound : 0 ≤ bound)
    (hmoment : (∫⁻ point in region,
      ENNReal.ofReal (((‖frobeniusHessian function point‖ + constant) ^ (6 / 5 : ℝ)) ^
        ((5 / 3 : ℝ) + increment))) ≤ ENNReal.ofReal bound)
    (small : Set SpatialPoint) (hsmall : MeasurableSet small) (hsubset : small ⊆ region) :
    (∫ point in small, hessianSquare function point) ≤
      bound ^ (2 / (2 + (6 / 5 : ℝ) * increment)) *
        (volume.real small) ^ (1 - 2 / (2 + (6 / 5 : ℝ) * increment)) := by
  have hcontinuous : Continuous (frobeniusHessian function) :=
    continuousOn_univ.mp (continuousOn_frobeniusHessian function univ
      (fun _ _ => hsmooth.contDiffAt))
  have hhigher := HigherMoment.moment_le_of_raised_envelope (volume.restrict region)
    (fun point => ‖frobeniusHessian function point‖) (fun _ => norm_nonneg _)
    constant increment bound hconstant hincrement hmoment
  have hfiniteSmall : (volume.restrict region) small ≠ ∞ := by
    rw [Measure.restrict_apply hsmall, inter_eq_left.mpr hsubset]
    exact ne_top_of_le_ne_top hregionFinite (measure_mono hsubset)
  have henergy := HigherMoment.integral_sq_le_moment_mul_measure (volume.restrict region)
    (fun point => ‖frobeniusHessian function point‖) hcontinuous.norm.measurable
    (fun _ => norm_nonneg _) (2 + (6 / 5 : ℝ) * increment) bound
    (by linarith [mul_pos (by norm_num : (0 : ℝ) < 6 / 5) hincrement])
    hbound hhigher small hfiniteSmall
  rw [Measure.restrict_restrict_of_subset hsubset] at henergy
  have hmeasure : (volume.restrict region).real small = volume.real small := by
    simp only [measureReal_def, Measure.restrict_apply hsmall, inter_eq_left.mpr hsubset]
  simpa only [norm_frobeniusHessian_sq, hmeasure] using henergy

theorem hessian_energies_tendsto_zero_of_raised_moments
    (function : ℕ → SpatialPoint → ℝ) (hsmooth : ∀ index, ContDiff ℝ (⊤ : ℕ∞) (function index))
    (region : Set SpatialPoint) (hregionFinite : volume region ≠ ∞)
    (constant increment bound : ℝ) (hconstant : 0 ≤ constant)
    (hincrement : 0 < increment) (hbound : 0 ≤ bound)
    (hmoment : ∀ index, (∫⁻ point in region,
      ENNReal.ofReal (((‖frobeniusHessian (function index) point‖ + constant) ^ (6 / 5 : ℝ)) ^
        ((5 / 3 : ℝ) + increment))) ≤ ENNReal.ofReal bound)
    (small : ℕ → Set SpatialPoint) (hsmall : ∀ index, MeasurableSet (small index))
    (hsubset : ∀ index, small index ⊆ region)
    (hsmallLimit : Tendsto (fun index => volume.real (small index)) atTop (𝓝 0)) :
    Tendsto (fun index => ∫ point in small index, hessianSquare (function index) point)
      atTop (𝓝 0) := by
  have hpower : 2 < 2 + (6 / 5 : ℝ) * increment := by
    linarith [mul_pos (by norm_num : (0 : ℝ) < 6 / 5) hincrement]
  have heta : 0 < 1 - 2 / (2 + (6 / 5 : ℝ) * increment) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr hpower)
  have hright : Tendsto (fun index =>
      bound ^ (2 / (2 + (6 / 5 : ℝ) * increment)) *
        (volume.real (small index)) ^ (1 - 2 / (2 + (6 / 5 : ℝ) * increment)))
      atTop (𝓝 0) := by
    simpa only [Real.zero_rpow heta.ne', mul_zero] using
      (hsmallLimit.rpow_const (Or.inr heta.le)).const_mul
        (bound ^ (2 / (2 + (6 / 5 : ℝ) * increment)))
  exact squeeze_zero
    (fun index => integral_nonneg fun point =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun index => hessian_energy_small_set_bound_of_raised_moment (function index) (hsmooth index)
      region hregionFinite constant increment bound hconstant hincrement hbound (hmoment index)
      (small index) (hsmall index) (hsubset index)) hright

end JSPPenrose.CompactFlatHessian
