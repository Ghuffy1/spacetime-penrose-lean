module

public import JSPPenrose.NaturalGrowthSourceMeasure

@[expose] public section
noncomputable section
namespace JSPPenrose
open MeasureTheory Metric Set
open scoped ENNReal

/-- A Hessian mass estimate is needed only at centers in the PDE region. Zero extension
and a change of center give the all-centers estimate used in the oscillation argument. -/
theorem morrey_of_zero_extension
    (region : Set (EuclideanSpace ℝ (Fin 3))) (hregion : MeasurableSet region)
    (density : EuclideanSpace ℝ (Fin 3) → ℝ) (commonRadius mass beta : ℝ) (hm : 0 ≤ mass)
    (hloc : ∀ y ∈ region, ∀ s : ℝ, 0 < s → s ≤ 2 * commonRadius →
      (∫⁻ z in closedBall y s, ENNReal.ofReal (density z)) ≤ ENNReal.ofReal (mass * s ^ (1 + beta))) :
    ∀ x s, 0 < s → s ≤ commonRadius →
      (∫⁻ z in ball x s, ENNReal.ofReal (region.indicator density z)) ≤
        ENNReal.ofReal ((mass * (2 : ℝ) ^ (1 + beta)) * s ^ (1 + beta)) := by
  classical
  intro x s hs hR
  have hfun : (fun z => ENNReal.ofReal (region.indicator density z)) =
      region.indicator (fun z => ENNReal.ofReal (density z)) := by
    funext z
    by_cases hz : z ∈ region <;> simp [hz]
  rw [hfun, setLIntegral_indicator hregion]
  by_cases hmeet : (region ∩ ball x s).Nonempty
  · obtain ⟨y, hy, hyx⟩ := hmeet
    have hsub : region ∩ ball x s ⊆ closedBall y (2 * s) := by
      intro z hz
      have h1 := mem_ball.mp hz.2
      have h2 := mem_ball.mp hyx
      apply mem_closedBall.mpr
      linarith only [dist_triangle_right z y x, h1, h2]
    refine (lintegral_mono_set hsub).trans ((hloc y hy (2*s) (by positivity) (by linarith)).trans_eq ?_)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hs.le, mul_assoc]
  · rw [not_nonempty_iff_eq_empty.mp hmeet, setLIntegral_empty]
    exact bot_le

end JSPPenrose
