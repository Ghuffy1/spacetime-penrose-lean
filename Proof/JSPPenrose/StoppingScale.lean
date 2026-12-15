module

public import Mathlib.Data.Nat.Find
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Selecting the first scale whose average exceeds a level. -/

@[expose] public section

namespace JSPPenrose.StoppingScale

open Filter
open MeasureTheory Metric Set
open scoped Topology

abbrev Point := EuclideanSpace ℝ (Fin 3)

theorem ball_average_exceeds_level_of_lower_bound
    (function : Point → ℝ) (center : Point) (radius lower level : ℝ)
    (hradius : 0 < radius) (hlevel : level < lower)
    (hintegrable : IntegrableOn function (ball center radius))
    (hlower : ∀ point ∈ ball center radius, lower ≤ function point) :
    level < ⨍ point in ball center radius, function point := by
  have hvolume : 0 < volume.real (ball center radius) :=
    ENNReal.toReal_pos (measure_ball_pos (μ := volume) center hradius).ne' measure_ball_lt_top.ne
  have hint : lower * volume.real (ball center radius) ≤
      ∫ point in ball center radius, function point := by
    calc
      _ = ∫ _ in ball center radius, lower := by rw [setIntegral_const]; simp [smul_eq_mul, mul_comm]
      _ ≤ _ := setIntegral_mono_on
        (integrableOn_const measure_ball_lt_top.ne) hintegrable isOpen_ball.measurableSet hlower
  rw [setAverage_eq]
  change level < (volume.real (ball center radius))⁻¹ *
    ∫ point in ball center radius, function point
  have hbound := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hvolume.le)
  have hcancel : (volume.real (ball center radius))⁻¹ *
      (lower * volume.real (ball center radius)) = lower := by
    field_simp [hvolume.ne']
  rw [hcancel] at hbound
  exact hlevel.trans_le hbound

theorem exists_first_high_average
    (average : ℕ → ℝ) (limit level : ℝ)
    (hlimit : Tendsto average atTop (𝓝 limit)) (hlevel : level < limit)
    (hinitial : ∀ index < 5, average index ≤ level) :
    ∃ index : ℕ, 5 ≤ index ∧ level < average index ∧
      ∀ previous < index, average previous ≤ level := by
  classical
  have hexists : ∃ index, level < average index :=
    ((tendsto_order.mp hlimit).1 level hlevel).exists
  let index := Nat.find hexists
  have hhigh : level < average index := Nat.find_spec hexists
  have hfirst : ∀ previous < index, average previous ≤ level := by
    intro previous hprevious
    exact le_of_not_gt (Nat.find_min hexists hprevious)
  have hindex : 5 ≤ index := by
    by_contra hsmall
    have h := hinitial index (Nat.lt_of_not_ge hsmall)
    exact (not_lt_of_ge h) hhigh
  exact ⟨index, hindex, hhigh, hfirst⟩

theorem dyadic_enlargement_control
    (radius : ℝ) (hradius : 0 < radius) (index : ℕ) (hindex : 5 ≤ index) :
    20 * (radius * (1 / 2 : ℝ) ^ index) ≤
        radius * (1 / 2 : ℝ) ^ (index - 5) ∧
      radius * (1 / 2 : ℝ) ^ (index - 5) =
        32 * (radius * (1 / 2 : ℝ) ^ index) := by
  have hsplit : (1 / 2 : ℝ) ^ index = (1 / 2 : ℝ) ^ (index - 5) * (1 / 2 : ℝ) ^ 5 := by
    rw [← pow_add, Nat.sub_add_cancel hindex]
  have hidentity : radius * (1 / 2 : ℝ) ^ (index - 5) =
      32 * (radius * (1 / 2 : ℝ) ^ index) := by
    rw [hsplit]
    ring
  refine ⟨?_, hidentity⟩
  rw [hidentity]
  have hpositive : 0 ≤ radius * (1 / 2 : ℝ) ^ index :=
    mul_nonneg hradius.le (pow_nonneg (by norm_num) index)
  nlinarith

theorem exists_small_high_average
    (function : Point → ℝ) (hcontinuous : Continuous function)
    (center : Point) (radius level : ℝ) (hradius : 0 < radius)
    (hlevel : level < function center) :
    ∃ index : ℕ, level < ⨍ point in ball center (radius * (1 / 2 : ℝ) ^ index),
      function point := by
  let lower := (level + function center) / 2
  have hlevelLower : level < lower := by dsimp only [lower]; linarith
  have hlowerValue : lower < function center := by dsimp only [lower]; linarith
  have hnear : ∀ᶠ point in 𝓝 center, lower < function point :=
    hcontinuous.continuousAt.eventually (eventually_gt_nhds hlowerValue)
  obtain ⟨delta, hdelta, hlocal⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  have hradii : Tendsto (fun index : ℕ => radius * (1 / 2 : ℝ) ^ index) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul radius
  obtain ⟨index, hindex⟩ := (hradii.eventually (eventually_lt_nhds hdelta)).exists
  have hpositive : 0 < radius * (1 / 2 : ℝ) ^ index :=
    mul_pos hradius (pow_pos (by norm_num) index)
  refine ⟨index, ball_average_exceeds_level_of_lower_bound function center _ lower level
    hpositive hlevelLower ?_ ?_⟩
  · exact hcontinuous.continuousOn.integrableOn_of_subset_isCompact
      (isCompact_closedBall center _) isOpen_ball.measurableSet ball_subset_closedBall
        measure_ball_lt_top.ne
  · intro point hpoint
    exact (hlocal point (ball_subset_ball hindex.le hpoint)).le

theorem exists_dyadic_stopping_ball
    (function : Point → ℝ) (hcontinuous : Continuous function)
    (center : Point) (radius level : ℝ) (hradius : 0 < radius)
    (hlevel : level < function center)
    (hlarge : ∀ index < 5,
      (⨍ point in ball center (radius * (1 / 2 : ℝ) ^ index), function point) ≤ level) :
    ∃ index : ℕ, 5 ≤ index ∧
      level < (⨍ point in ball center (radius * (1 / 2 : ℝ) ^ index), function point) ∧
      (∀ previous < index,
        (⨍ point in ball center (radius * (1 / 2 : ℝ) ^ previous), function point) ≤ level) ∧
      20 * (radius * (1 / 2 : ℝ) ^ index) ≤ radius * (1 / 2 : ℝ) ^ (index - 5) := by
  classical
  have hexists := exists_small_high_average function hcontinuous center radius level hradius hlevel
  let predicate := fun index : ℕ =>
    level < ⨍ point in ball center (radius * (1 / 2 : ℝ) ^ index), function point
  let index := Nat.find hexists
  have hhigh : predicate index := Nat.find_spec hexists
  have hindex : 5 ≤ index := by
    by_contra hsmall
    exact (not_lt_of_ge (hlarge index (Nat.lt_of_not_ge hsmall))) hhigh
  refine ⟨index, hindex, hhigh, ?_, (dyadic_enlargement_control radius hradius index hindex).1⟩
  intro previous hprevious
  exact le_of_not_gt (Nat.find_min hexists hprevious)

end JSPPenrose.StoppingScale
