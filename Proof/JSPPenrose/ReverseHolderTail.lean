module

public import JSPPenrose.StoppingBallCover
public import JSPPenrose.StoppingBallEstimates
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The actual nested tail estimate from a local reverse Holder inequality. -/

@[expose] public section

noncomputable section

namespace JSPPenrose.StoppingScale

open Filter MeasureTheory Metric Set
open scoped ENNReal BigOperators

theorem nested_tail_of_reverse_holder
    (function : Point → ℝ) (hcontinuous : Continuous function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (center : Point) (innerRadius outerRadius coefficient level : ℝ)
    (hinner : 0 ≤ innerRadius) (hradii : innerRadius < outerRadius)
    (hcoefficient : 0 ≤ coefficient) (hlevel : 0 < level)
    (hmass : (∫ point in ball center outerRadius, function point) ≤
      level * volume.real (ball (0 : Point) ((outerRadius - innerRadius) / 16)))
    (hreverse : ∀ point radius, 0 < radius → ball point (4 * radius) ⊆ ball center outerRadius →
      (∫ other in ball point radius, function other ^ (5 / 3 : ℝ)) ≤
        coefficient * volume.real (ball point radius) *
          (⨍ other in ball point (4 * radius), function other) ^ (5 / 3 : ℝ)) :
    (∫⁻ point in ball center innerRadius ∩ {point | level < function point},
      ENNReal.ofReal (function point ^ (5 / 3 : ℝ))) ≤
      ENNReal.ofReal (16000 * coefficient) * ENNReal.ofReal (level ^ (2 / 3 : ℝ)) *
        (∫⁻ point in ball center outerRadius ∩ {point | level / 2 < function point},
          ENNReal.ofReal (function point)) := by
  let gap := outerRadius - innerRadius
  have hgap : 0 < gap := sub_pos.mpr hradii
  have houter : 0 < outerRadius := hinner.trans_lt hradii
  have hintegrable : IntegrableOn function (ball center outerRadius) :=
    hcontinuous.continuousOn.integrableOn_of_subset_isCompact (isCompact_closedBall center _)
      isOpen_ball.measurableSet ball_subset_closedBall measure_ball_lt_top.ne
  have hlarge (point : Point) (hpoint : point ∈ ball center innerRadius) :
      ball point gap ⊆ ball center outerRadius := by
    apply ball_subset_ball'
    have hdist : dist point center < innerRadius := hpoint
    dsimp only [gap]
    linarith
  obtain ⟨indices, scales, hindices, hcountable, hdisjoint, hcover, hstopping⟩ :=
    exists_disjoint_stopping_ball_cover function hcontinuous (ball center innerRadius) gap level hgap
      (fun point hpoint => first_five_averages_le_of_outer_mass function hcontinuous hnonnegative
        point (ball center outerRadius) gap level hgap hlevel.le (hlarge point hpoint) hintegrable hmass)
  letI : Countable indices := hcountable.to_subtype
  let radii := fun point : indices => gap * (1 / 2 : ℝ) ^ scales point
  have hradius (point : indices) : 0 < radii point := mul_pos hgap (pow_pos (by norm_num) _)
  have hstopped (point : indices) := hstopping point point.property
  have hancestor (point : indices) : gap * (1 / 2 : ℝ) ^ (scales point - 5) ≤ gap := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (pow_le_one₀ (n := scales point - 5) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) hgap.le
  have henlarged (point : indices) : ball (point : Point) (20 * radii point) ⊆ ball center outerRadius :=
    (ball_subset_ball ((hstopped point).2.2.2.trans (hancestor point))).trans
      (hlarge point (hindices point.property).1)
  have hsmall (point : indices) : ball (point : Point) (radii point) ⊆ ball center outerRadius :=
    (ball_subset_ball (by have := (hradius point).le; linarith)).trans (henlarged point)
  have hmeasurable := hcontinuous.measurable
  have hpowerContinuous : Continuous (fun point => function point ^ (5 / 3 : ℝ)) :=
    hcontinuous.rpow_const (fun _ => Or.inr (by norm_num))
  rw [show (2 / 3 : ℝ) = 5 / 3 - 1 by norm_num]
  apply StoppingBallTail.tail_bound_of_disjoint_cover volume
    (fun point => ENNReal.ofReal (function point ^ (5 / 3 : ℝ)))
    (ball center innerRadius ∩ {point | level < function point}) (ball center outerRadius)
    isOpen_ball.measurableSet
    (fun point : indices => ball (point : Point) (radii point))
    (fun point : indices => ball (point : Point) (5 * radii point))
    (fun _ => isOpen_ball.measurableSet) (hdisjoint.subtype _ _) hsmall
    (by
      intro point hpoint
      obtain ⟨other, hother⟩ := mem_iUnion.mp (hcover hpoint)
      obtain ⟨hindex, hmember⟩ := mem_iUnion.mp hother
      exact mem_iUnion.mpr ⟨⟨other, hindex⟩, hmember⟩)
    function hmeasurable (16000 * coefficient) level (5 / 3)
  intro point
  have hpower := enlarged_ball_power_integral_le function hcontinuous hnonnegative point
    (radii point) level coefficient (hradius point) hlevel hcoefficient (hstopped point).2.1.le
    (enlarged_stopping_average_le function hcontinuous hnonnegative point gap level hgap
      (scales point) (hstopped point).1 (hstopped point).2.2.1)
    (by
      have h := hreverse point (5 * radii point) (mul_pos (by norm_num) (hradius point))
      simpa only [show (4 : ℝ) * (5 * radii point) = 20 * radii point by ring] using
        h (by simpa only [show (4 : ℝ) * (5 * radii point) = 20 * radii point by ring] using henlarged point))
  have hsmallIntegrable : IntegrableOn function (ball (point : Point) (radii point)) :=
    hintegrable.mono_set (hsmall point)
  have hpowerIntegrable : IntegrableOn (fun other => function other ^ (5 / 3 : ℝ))
      (ball (point : Point) (5 * radii point)) :=
    hpowerContinuous.continuousOn.integrableOn_of_subset_isCompact (isCompact_closedBall _ _)
      isOpen_ball.measurableSet ball_subset_closedBall measure_ball_lt_top.ne
  have hsmallMass : ENNReal.ofReal level * volume (ball (point : Point) (radii point)) ≤
      ∫⁻ other in ball (point : Point) (radii point), ENNReal.ofReal (function other) := by
    have havg := (hstopped point).2.1.le
    change level ≤ ⨍ other in ball (point : Point) (radii point), function other at havg
    rw [setAverage_eq] at havg
    have hvolume : 0 < volume.real (ball (point : Point) (radii point)) :=
      ENNReal.toReal_pos (measure_ball_pos (μ := volume) (point : Point) (hradius point)).ne' measure_ball_lt_top.ne
    have hreal := mul_le_mul_of_nonneg_left havg hvolume.le
    simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hvolume.ne', one_mul] at hreal
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul hvolume.le, ofReal_integral_eq_lintegral_ofReal hsmallIntegrable
      (Eventually.of_forall hnonnegative), measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne] at h
    simpa only [mul_comm] using h
  have hhalf := StoppingBallTail.mass_le_twice_superlevel_mass volume function hmeasurable
    (ball (point : Point) (radii point)) isOpen_ball.measurableSet level hlevel.le
    (by
      rw [← ofReal_integral_eq_lintegral_ofReal hsmallIntegrable (Eventually.of_forall hnonnegative)]
      exact ENNReal.ofReal_ne_top) hsmallMass
  have hpowerENN := ENNReal.ofReal_le_ofReal hpower
  rw [ofReal_integral_eq_lintegral_ofReal hpowerIntegrable
    (Eventually.of_forall fun _ => Real.rpow_nonneg (hnonnegative _) _),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 8000 * coefficient * level ^ (2 / 3 : ℝ)),
    ofReal_integral_eq_lintegral_ofReal hsmallIntegrable (Eventually.of_forall hnonnegative)] at hpowerENN
  calc
    _ ≤ ENNReal.ofReal (8000 * coefficient * level ^ (2 / 3 : ℝ)) *
        (∫⁻ other in ball (point : Point) (radii point), ENNReal.ofReal (function other)) := hpowerENN
    _ ≤ ENNReal.ofReal (8000 * coefficient * level ^ (2 / 3 : ℝ)) *
        (2 * ∫⁻ other in ball (point : Point) (radii point) ∩ {other | level / 2 < function other},
          ENNReal.ofReal (function other)) := mul_le_mul_right hhalf _
    _ = _ := by
      rw [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num]
      have hconstant : ENNReal.ofReal (8000 * coefficient * level ^ (2 / 3 : ℝ)) * 2 =
          ENNReal.ofReal (16000 * coefficient) * ENNReal.ofReal (level ^ (2 / 3 : ℝ)) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 8000 * coefficient * level ^ (2 / 3 : ℝ)),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 16000 * coefficient)]
        congr 1
        ring
      rw [← mul_assoc, hconstant]

end JSPPenrose.StoppingScale
