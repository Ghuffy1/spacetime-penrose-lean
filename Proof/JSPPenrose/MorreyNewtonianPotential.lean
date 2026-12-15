module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! A local Newtonian kernel bound from a Morrey mass estimate with an explicit radius. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal NNReal

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

private theorem inverse_distance_le_dyadic_sum (center point : E) (radius : ℝ)
    (hradius : 0 < radius) (hpoint : point ∈ ball center radius) :
    ENNReal.ofReal ((dist center point)⁻¹) ≤
      ∑' index : ℕ, (closedBall center (radius * (1 / 2 : ℝ) ^ index)).indicator
        (fun _ => ENNReal.ofReal (2 / (radius * (1 / 2 : ℝ) ^ index))) point := by
  by_cases hzero : dist center point = 0
  · simp only [hzero, inv_zero, ENNReal.ofReal_zero]
    exact zero_le
  have hdistance : 0 < dist center point := lt_of_le_of_ne dist_nonneg (Ne.symm hzero)
  have hinside : dist center point < radius := by
    simpa only [mem_ball, dist_comm] using hpoint
  obtain ⟨index, hlower, hupper⟩ := exists_nat_pow_near_of_lt_one
    (div_pos hdistance hradius) ((div_le_one hradius).mpr hinside.le)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hclosed : point ∈ closedBall center (radius * (1 / 2 : ℝ) ^ index) := by
    rw [mem_closedBall, dist_comm]
    have h := (div_le_iff₀ hradius).mp hupper
    simpa only [mul_comm] using h
  have hhalf : (radius * (1 / 2 : ℝ) ^ index) / 2 < dist center point := by
    have h := (lt_div_iff₀ hradius).mp hlower
    simp only [pow_succ] at h
    nlinarith only [h]
  have hdenominator : 0 < (radius * (1 / 2 : ℝ) ^ index) / 2 := by positivity
  have hinverse : (dist center point)⁻¹ ≤ 2 / (radius * (1 / 2 : ℝ) ^ index) := by
    have h := one_div_le_one_div_of_le hdenominator hhalf.le
    have hreciprocal : 1 / ((radius * (1 / 2 : ℝ) ^ index) / 2) =
        2 / (radius * (1 / 2 : ℝ) ^ index) := by
      field_simp
    calc
      (dist center point)⁻¹ ≤ 1 / ((radius * (1 / 2 : ℝ) ^ index) / 2) := by
        simpa only [one_div] using h
      _ = _ := hreciprocal
  exact (ENNReal.ofReal_le_ofReal hinverse).trans
    (by simpa only [indicator_of_mem hclosed] using
      (le_tsum (fun index : ℕ =>
        (closedBall center (radius * (1 / 2 : ℝ) ^ index)).indicator
          (fun _ => ENNReal.ofReal (2 / (radius * (1 / 2 : ℝ) ^ index))) point) index))

theorem measure_zero_distance_eq_zero_of_morrey
    (measure : Measure E) (center : E) (radius bound exponent : ℝ)
    (hradius : 0 < radius) (hexponent : 0 < exponent)
    (hmorrey : ∀ size : ℝ, 0 < size → size ≤ radius →
      measure (closedBall center size) ≤ ENNReal.ofReal (bound * size ^ (1 + exponent))) :
    measure {point | dist center point = 0} = 0 := by
  have hscale : Tendsto (fun index : ℕ => radius * (1 / 2 : ℝ) ^ index) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul radius
  have hpower : Tendsto
      (fun index : ℕ => bound * (radius * (1 / 2 : ℝ) ^ index) ^ (1 + exponent))
      atTop (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 (1 + exponent)
      (Or.inr (by linarith))).tendsto.comp hscale).const_mul bound
    simpa only [Function.comp_apply, Real.zero_rpow (by linarith : 1 + exponent ≠ 0), mul_zero] using h
  have hlimit : Tendsto
      (fun index : ℕ => ENNReal.ofReal (bound * (radius * (1 / 2 : ℝ) ^ index) ^ (1 + exponent)))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hpower
  apply le_antisymm _ zero_le
  apply ge_of_tendsto' hlimit
  intro index
  have hsize : 0 < radius * (1 / 2 : ℝ) ^ index := by positivity
  have hsizeRadius : radius * (1 / 2 : ℝ) ^ index ≤ radius := by
    exact (mul_le_mul_of_nonneg_left
      (pow_le_one₀ (n := index) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)) hradius.le).trans_eq (mul_one radius)
  refine (measure_mono (fun point hpoint => ?_)).trans (hmorrey _ hsize hsizeRadius)
  rw [mem_closedBall, dist_comm, hpoint]
  exact hsize.le

theorem newtonian_potential_le_of_morrey_closedBall
    (measure : Measure E) (center : E) (radius bound exponent : ℝ)
    (hradius : 0 < radius) (hbound : 0 ≤ bound) (hexponent : 0 < exponent)
    (hmorrey : ∀ size : ℝ, 0 < size → size ≤ radius →
      measure (closedBall center size) ≤ ENNReal.ofReal (bound * size ^ (1 + exponent))) :
    (∫⁻ point in ball center radius, ENNReal.ofReal ((dist center point)⁻¹) ∂measure) ≤
      ENNReal.ofReal ((2 * bound * radius ^ exponent) / (1 - (1 / 2 : ℝ) ^ exponent)) := by
  let scale := fun index : ℕ => radius * (1 / 2 : ℝ) ^ index
  let shell := fun index : ℕ => (closedBall center (scale index)).indicator
    (fun _ => ENNReal.ofReal (2 / scale index))
  have hscale (index : ℕ) : 0 < scale index := by dsimp only [scale]; positivity
  have hscaleRadius (index : ℕ) : scale index ≤ radius := by
    exact (mul_le_mul_of_nonneg_left
      (pow_le_one₀ (n := index) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1))
      hradius.le).trans_eq (mul_one radius)
  have hshellMeasurable (index : ℕ) : Measurable (shell index) :=
    measurable_const.indicator measurableSet_closedBall
  have hpotential :
      (∫⁻ point in ball center radius, ENNReal.ofReal ((dist center point)⁻¹) ∂measure) ≤
        ∑' index : ℕ, ENNReal.ofReal (2 / scale index) * measure (closedBall center (scale index)) := by
    calc
      _ ≤ ∫⁻ point in ball center radius, ∑' index, shell index point ∂measure := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_ball] with point hpoint
        exact inverse_distance_le_dyadic_sum center point radius hradius hpoint
      _ ≤ ∫⁻ point, ∑' index, shell index point ∂measure :=
        setLIntegral_le_lintegral _ _
      _ = ∑' index : ℕ, ∫⁻ point, shell index point ∂measure :=
        lintegral_tsum (fun index => (hshellMeasurable index).aemeasurable)
      _ = _ := by
        congr 1
        funext index
        exact lintegral_indicator_const measurableSet_closedBall _
  have hcoefficient (index : ℕ) :
      (2 / scale index) * (bound * scale index ^ (1 + exponent)) =
        (2 * bound * radius ^ exponent) * ((1 / 2 : ℝ) ^ exponent) ^ index := by
    rw [Real.rpow_add (hscale index), Real.rpow_one,
      show (2 / scale index) * (bound * (scale index * scale index ^ exponent)) =
        2 * bound * scale index ^ exponent by field_simp [(hscale index).ne'] <;> ring]
    dsimp only [scale]
    rw [Real.mul_rpow hradius.le (by positivity),
      ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  have hseries := (summable_geometric_of_lt_one
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) exponent)
    (Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) hexponent)).mul_left
        (2 * bound * radius ^ exponent)
  calc
    _ ≤ ∑' index : ℕ, ENNReal.ofReal (2 / scale index) * measure (closedBall center (scale index)) :=
      hpotential
    _ ≤ ∑' index : ℕ, ENNReal.ofReal
        ((2 * bound * radius ^ exponent) * ((1 / 2 : ℝ) ^ exponent) ^ index) := by
      apply tsum_le_tsum
      intro index
      calc
        _ ≤ ENNReal.ofReal (2 / scale index) *
            ENNReal.ofReal (bound * scale index ^ (1 + exponent)) :=
          mul_le_mul_right (hmorrey _ (hscale index) (hscaleRadius index)) _
        _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), hcoefficient index]
    _ = ENNReal.ofReal
        (∑' index : ℕ, (2 * bound * radius ^ exponent) * ((1 / 2 : ℝ) ^ exponent) ^ index) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun index => by positivity) hseries).symm
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) exponent)
        (Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) hexponent)] <;> simp only [div_eq_mul_inv]

theorem newtonian_potential_le_of_morrey_radius
    (measure : Measure E) (center : E) (commonRadius bound exponent : ℝ)
    (hcommonRadius : 0 < commonRadius) (hbound : 0 ≤ bound) (hexponent : 0 < exponent)
    (hmorrey : ∀ size : ℝ, 0 < size → size ≤ commonRadius →
      measure (closedBall center size) ≤ ENNReal.ofReal (bound * size ^ (1 + exponent)))
    {radius : ℝ} (hradius : 0 < radius) (hsmall : radius ≤ commonRadius) :
    (∫⁻ point in ball center radius, ENNReal.ofReal ((dist center point)⁻¹) ∂measure) ≤
      ENNReal.ofReal ((2 * bound * radius ^ exponent) / (1 - (1 / 2 : ℝ) ^ exponent)) :=
  newtonian_potential_le_of_morrey_closedBall measure center radius bound exponent
    hradius hbound hexponent (fun size hsize hle => hmorrey size hsize (hle.trans hsmall))

theorem newtonian_kernel_integrable_of_morrey
    (measure : Measure E) (center : E) (radius bound exponent : ℝ)
    (hradius : 0 < radius) (hbound : 0 ≤ bound) (hexponent : 0 < exponent)
    (hmorrey : ∀ size : ℝ, 0 < size → size ≤ radius →
      measure (closedBall center size) ≤ ENNReal.ofReal (bound * size ^ (1 + exponent))) :
    IntegrableOn (fun point => (dist center point)⁻¹) (ball center radius) measure := by
  have hmeasurable : Measurable (fun point : E => (dist center point)⁻¹) :=
    (continuous_const.dist continuous_id).measurable.inv
  refine ⟨hmeasurable.aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun point => inv_nonneg.mpr dist_nonneg)).mpr
  exact (newtonian_potential_le_of_morrey_closedBall measure center radius bound exponent
    hradius hbound hexponent hmorrey).trans_lt ENNReal.ofReal_lt_top

theorem exists_small_newtonian_potential_radius
    (commonRadius bound exponent error : ℝ) (hcommonRadius : 0 < commonRadius)
    (hbound : 0 ≤ bound) (hexponent : 0 < exponent) (herror : 0 < error) :
    ∃ radius : ℝ, 0 < radius ∧ radius ≤ commonRadius ∧
      ∀ (measure : Measure E) (center : E),
        (∀ size : ℝ, 0 < size → size ≤ commonRadius →
          measure (closedBall center size) ≤ ENNReal.ofReal (bound * size ^ (1 + exponent))) →
        (∫⁻ point in ball center radius, ENNReal.ofReal ((dist center point)⁻¹) ∂measure) ≤
          ENNReal.ofReal error := by
  let radii := fun index : ℕ => commonRadius * (1 / 2 : ℝ) ^ index
  have hradii : Tendsto radii atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul commonRadius
  have hboundTendsto : Tendsto
      (fun index => (2 * bound * radii index ^ exponent) /
        (1 - (1 / 2 : ℝ) ^ exponent)) atTop (𝓝 0) := by
    have h := (((Real.continuousAt_rpow_const 0 exponent (Or.inr hexponent.le)).tendsto.comp
      hradii).const_mul (2 * bound)).div_const (1 - (1 / 2 : ℝ) ^ exponent)
    simpa only [Function.comp_apply, Real.zero_rpow hexponent.ne', mul_zero, zero_div] using h
  obtain ⟨index, hindex⟩ := ((tendsto_order.mp hboundTendsto).2 error herror).exists
  have hradius : 0 < radii index := by dsimp only [radii]; positivity
  have hsmall : radii index ≤ commonRadius :=
    (mul_le_mul_of_nonneg_left
      (pow_le_one₀ (n := index) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)) hcommonRadius.le).trans_eq (mul_one commonRadius)
  refine ⟨radii index, hradius, hsmall, ?_⟩
  intro measure center hmorrey
  exact (newtonian_potential_le_of_morrey_radius measure center commonRadius bound exponent
    hcommonRadius hbound hexponent hmorrey hradius hsmall).trans
    (ENNReal.ofReal_le_ofReal hindex.le)

theorem newtonian_potential_le_of_morrey_ball
    (measure : Measure E) (center : E) (commonRadius bound exponent : ℝ)
    (hcommonRadius : 0 < commonRadius) (hbound : 0 ≤ bound) (hexponent : 0 < exponent)
    (hmorrey : ∀ size : ℝ, 0 < size → size ≤ commonRadius →
      measure (ball center size) ≤ ENNReal.ofReal (bound * size ^ (1 + exponent)))
    {radius : ℝ} (hradius : 0 < radius) (hsmall : 2 * radius ≤ commonRadius) :
    (∫⁻ point in ball center radius, ENNReal.ofReal ((dist center point)⁻¹) ∂measure) ≤
      ENNReal.ofReal
        ((2 * (bound * (2 : ℝ) ^ (1 + exponent)) * radius ^ exponent) /
          (1 - (1 / 2 : ℝ) ^ exponent)) := by
  apply newtonian_potential_le_of_morrey_closedBall measure center radius
    (bound * (2 : ℝ) ^ (1 + exponent)) exponent hradius (by positivity) hexponent
  intro size hsize hsizeRadius
  calc
    measure (closedBall center size) ≤ measure (ball center (2 * size)) :=
      measure_mono (closedBall_subset_ball (by linarith))
    _ ≤ ENNReal.ofReal (bound * (2 * size) ^ (1 + exponent)) :=
      hmorrey (2 * size) (by positivity) (by linarith)
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hsize.le]; congr 1; ring

theorem natural_growth_source_measure_morrey
    (density : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞)
    (commonRadius bound exponent constant coefficient : ℝ)
    (hcommonRadius : commonRadius ≤ 1) (hbound : 0 ≤ bound)
    (hconstant : 0 ≤ constant) (hcoefficient : 0 ≤ coefficient)
    (hexponent : exponent ≤ 2)
    (hmorrey : ∀ center size, 0 < size → size ≤ commonRadius →
      (∫⁻ point in ball center size, density point) ≤
        ENNReal.ofReal (bound * size ^ (1 + exponent))) :
    ∀ center size, 0 < size → size ≤ commonRadius →
      (ENNReal.ofReal constant • (volume : Measure (EuclideanSpace ℝ (Fin 3))) +
        ENNReal.ofReal coefficient • volume.withDensity density) (ball center size) ≤
          ENNReal.ofReal
            ((constant * (Real.pi * 4 / 3) + coefficient * bound) * size ^ (1 + exponent)) := by
  intro center size hsize hsmall
  have hpower : size ^ (3 : ℕ) ≤ size ^ (1 + exponent) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hsize (hsmall.trans hcommonRadius)
      (by simpa using (show 1 + exponent ≤ (3 : ℝ) by linarith))
  have hvolume : volume (ball center size) ≤
      ENNReal.ofReal ((Real.pi * 4 / 3) * size ^ (1 + exponent)) := by
    rw [EuclideanSpace.volume_ball_fin_three,
      ← ENNReal.ofReal_pow hsize.le,
      ← ENNReal.ofReal_mul (pow_nonneg hsize.le _)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [mul_le_mul_of_nonneg_left hpower (by positivity : 0 ≤ Real.pi * 4 / 3)]
  calc
    _ = ENNReal.ofReal constant * volume (ball center size) +
        ENNReal.ofReal coefficient * (∫⁻ point in ball center size, density point) := by
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        MeasureTheory.withDensity_apply density measurableSet_ball]
    _ ≤ ENNReal.ofReal constant *
          ENNReal.ofReal ((Real.pi * 4 / 3) * size ^ (1 + exponent)) +
        ENNReal.ofReal coefficient * ENNReal.ofReal (bound * size ^ (1 + exponent)) :=
      add_le_add (mul_le_mul_right hvolume _) (mul_le_mul_right (hmorrey center size hsize hsmall) _)
    _ = _ := by
      rw [← ENNReal.ofReal_mul hconstant, ← ENNReal.ofReal_mul hcoefficient,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end

end JSPPenrose
