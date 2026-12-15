import WeightedSobolevEnergy
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Ring

namespace JSPPenrose.ClosedFloorEstimates

open Filter MeasureTheory Set
open scoped ENNReal NNReal

private abbrev Chart := EuclideanSpace ℝ (Fin 3)

private theorem memLp_on_compact {region : Set Chart} (hregion : IsCompact region)
    {value : Chart → ℝ} (hvalue : Continuous value) (exponent : ℝ≥0∞) :
    MemLp value exponent (volume.restrict region) := by
  let : IsFiniteMeasure (volume.restrict region) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hregion.measure_lt_top⟩
  obtain ⟨bound, hbound⟩ := hregion.bddAbove_image hvalue.norm.continuousOn
  apply MemLp.of_bound hvalue.aestronglyMeasurable bound
  exact (ae_restrict_iff' hregion.isClosed.measurableSet).2
    (Eventually.of_forall fun point hpoint => hbound ⟨point, hpoint, rfl⟩)

private theorem lpNorm_sq_eq_power_integral {E : Type*} [NormedAddCommGroup E]
    (measure : Measure Chart) (value : Chart → E) {exponent : ℝ≥0} (hexponent : exponent ≠ 0)
    (hvalue : AEStronglyMeasurable value measure) :
    (lpNorm value exponent measure) ^ 2 =
      (∫ point, ‖value point‖ ^ (exponent : ℝ) ∂measure) ^ (2 / (exponent : ℝ)) := by
  rw [lpNorm_nnreal_eq_integral_norm_rpow hexponent hvalue, ← Real.rpow_natCast,
    ← Real.rpow_mul (integral_nonneg fun point => Real.rpow_nonneg (norm_nonneg _) _)]
  congr 1
  push_cast
  ring

private theorem base_sobolev_sq (region : Set Chart) (hregion : IsCompact region)
    (test : Chart → ℝ) (htest : ContDiff ℝ 1 test) (hsupport : tsupport test ⊆ region) :
    let measure := (volume : Measure Chart).restrict region
    let constant := SNormLESNormFDerivOfEqConst ℝ (volume : Measure Chart) (4 / 3)
    (∫ point, |test point| ^ (12 / 5 : ℝ) ∂measure) ^ (5 / 6 : ℝ) ≤
      (constant : ℝ) ^ 2 *
        (∫ point, ‖fderiv ℝ test point‖ ^ (4 / 3 : ℝ) ∂measure) ^ (3 / 2 : ℝ) := by
  dsimp only
  let measure := (volume : Measure Chart).restrict region
  let p : ℝ≥0 := 4 / 3
  let q : ℝ≥0 := 12 / 5
  let constant := SNormLESNormFDerivOfEqConst ℝ (volume : Measure Chart) p
  have hp : p ≠ 0 := by norm_num [p]
  have hq : q ≠ 0 := by norm_num [q]
  have hcompact : HasCompactSupport test :=
    hregion.of_isClosed_subset isClosed_closure hsupport
  have hderiv := htest.continuous_fderiv (by simp)
  have hcompactDeriv := hcompact.fderiv (𝕜 := ℝ)
  have hderivLp : MemLp (fderiv ℝ test) p (volume : Measure Chart) :=
    hderiv.memLp_of_hasCompactSupport hcompactDeriv
  have hsobolev := eLpNorm_le_eLpNorm_fderiv_of_eq (volume : Measure Chart)
    htest hcompact (p := p) (p' := q)
    ((le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 3)).2 (by norm_num))
    (by simp [Chart]) (by norm_num [p, q, Chart])
  have hnorm := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hderivLp.eLpNorm_ne_top) hsobolev
  have hreal : lpNorm test q measure ≤ (constant : ℝ) * lpNorm (fderiv ℝ test) p measure := by
    simp only [measure, lpNorm, eLpNorm_restrict_eq_of_support_subset
      htest.continuous.aestronglyMeasurable (subset_closure.trans hsupport),
      eLpNorm_restrict_eq_of_support_subset hderiv.aestronglyMeasurable
        ((support_fderiv_subset ℝ).trans hsupport)]
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, constant] using hnorm
  have hsquare := (sq_le_sq₀ lpNorm_nonneg (mul_nonneg constant.coe_nonneg lpNorm_nonneg)).2 hreal
  rw [mul_pow, lpNorm_sq_eq_power_integral _ _ hq htest.continuous.aestronglyMeasurable,
    lpNorm_sq_eq_power_integral _ _ hp hderiv.aestronglyMeasurable] at hsquare
  norm_num [p, q, constant, measure, Real.norm_eq_abs] at hsquare ⊢
  exact hsquare

/-- Weighted Sobolev on a Euclidean base patch with the exponents used for height iteration. -/
theorem weighted_chart_sobolev (region : Set Chart) (hregion : IsCompact region)
    (test weight : Chart → ℝ) (htest : ContDiff ℝ 1 test) (hsupport : tsupport test ⊆ region)
    (hweight : Continuous weight) (hpositive : ∀ point, 0 < weight point) :
    let measure := (volume : Measure Chart).restrict region
    let constant := SNormLESNormFDerivOfEqConst ℝ (volume : Measure Chart) (4 / 3)
    let derivativeEnergy := ∫ point, ‖fderiv ℝ test point‖ ^ 2 / weight point ∂measure
    let mass := ∫ point, weight point ^ 2 ∂measure
    let valueEnergy := ∫ point, (weight point * |test point|) ^ 2 ∂measure
    (∫ point, weight point * |test point| ^ (11 / 5 : ℝ) ∂measure) ^ (10 / 11 : ℝ) ≤
      (constant : ℝ) ^ 2 * mass ^ (1 / 2 : ℝ) * derivativeEnergy + valueEnergy := by
  let measure := (volume : Measure Chart).restrict region
  let constant := SNormLESNormFDerivOfEqConst ℝ (volume : Measure Chart) (4 / 3)
  let derivativeEnergy := ∫ point, ‖fderiv ℝ test point‖ ^ 2 / weight point ∂measure
  let mass := ∫ point, weight point ^ 2 ∂measure
  let valueEnergy := ∫ point, (weight point * |test point|) ^ 2 ∂measure
  let energy := (constant : ℝ) ^ 2 * mass ^ (1 / 2 : ℝ) * derivativeEnergy + valueEnergy
  have hderiv := htest.continuous_fderiv (by simp)
  have htestAbs := htest.continuous.abs
  have hderivNorm : Continuous (fun point => ‖fderiv ℝ test point‖) := hderiv.norm
  have hratio : Continuous (fun point => |‖fderiv ℝ test point‖| ^ 2 / weight point) :=
    (hderivNorm.abs.pow 2).div hweight (fun point => (hpositive point).ne')
  have hratioPower := hratio.rpow_const (p := 2 / 3)
    (fun point => Or.inr (show (0 : ℝ) ≤ 2 / 3 by norm_num))
  have hweightPower := hweight.rpow_const (p := 2 / 3)
    (fun point => Or.inl (hpositive point).ne')
  have hderivativeBound := weighted_derivative_energy measure weight
    (fun point => ‖fderiv ℝ test point‖) hpositive
    (memLp_on_compact hregion hratioPower _) (memLp_on_compact hregion hweightPower _)
  simp only [abs_of_nonneg (norm_nonneg _)] at hderivativeBound
  have hmassNonneg : 0 ≤ mass := integral_nonneg fun point => sq_nonneg _
  have hderivativeEnergyNonneg : 0 ≤ derivativeEnergy :=
    integral_nonneg fun point => div_nonneg (sq_nonneg _) (hpositive point).le
  have hvalueEnergyNonneg : 0 ≤ valueEnergy := integral_nonneg fun point => sq_nonneg _
  have hcoreNonneg : 0 ≤ (constant : ℝ) ^ 2 * mass ^ (1 / 2 : ℝ) * derivativeEnergy :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hmassNonneg _)) hderivativeEnergyNonneg
  have henergy : 0 ≤ energy := add_nonneg hcoreNonneg hvalueEnergyNonneg
  have hvalue : valueEnergy ≤ energy := by dsimp only [energy]; linarith only [hcoreNonneg]
  have hbase : (∫ point, |test point| ^ (12 / 5 : ℝ) ∂measure) ^ (5 / 6 : ℝ) ≤ energy := by
    refine (base_sobolev_sq region hregion test htest hsupport).trans ?_
    have hproduct := mul_le_mul_of_nonneg_left hderivativeBound (sq_nonneg (constant : ℝ))
    change (constant : ℝ) ^ 2 *
        (∫ point, ‖fderiv ℝ test point‖ ^ (4 / 3 : ℝ) ∂measure) ^ (3 / 2 : ℝ) ≤
      (constant : ℝ) ^ 2 * (derivativeEnergy * mass ^ (1 / 2 : ℝ)) at hproduct
    dsimp only [energy]
    nlinarith only [hproduct, hvalueEnergyNonneg]
  have htestPower := htestAbs.rpow_const (p := 6 / 5)
    (fun point => Or.inr (show (0 : ℝ) ≤ 6 / 5 by norm_num))
  exact weighted_eleven_fifths_energy measure weight test
    (fun point => (hpositive point).le) (memLp_on_compact hregion (hweight.mul htestAbs) _)
    (memLp_on_compact hregion htestPower _) energy henergy hvalue hbase

end JSPPenrose.ClosedFloorEstimates

#print axioms JSPPenrose.ClosedFloorEstimates.weighted_chart_sobolev
