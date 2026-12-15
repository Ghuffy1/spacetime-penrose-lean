import JSPPenrose.TwistLogIntegral

/-! The singular projected energy is locally integrable by Fatou, including at interior null points. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

variable [T2Space X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

variable {η : X → ℝ} {a : ℝ}

namespace Equations
variable (H : Equations R)
include H

omit [T2Space X] in
lemma cost_sign (η : X → ℝ) (a : ℝ) (x : X) : 0 ≤ cost R η a x := by
  unfold cost
  rw [mul_assoc]
  exact div_nonneg (mul_nonneg (sq_nonneg _) ((mul_nonneg (by norm_num)
    (inner_nonneg d x _)).trans (H.project_le x))) (sq_nonneg _)

theorem limit (e : AsymptoticEnd X)
    (hu : ∀ x ∈ (𝓡∂ 3).interior X, 0 < R.u x)
    (h : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ η) (hc : HasCompactSupport η)
    (hi : tsupport η ⊆ (𝓡∂ 3).interior X) :
    Integrable (cost R η 0) d.volume := by
  let a (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have hm : Measurable (cost R η 0) :=
    (((h.continuous.measurable.pow_const 2).mul R.lapse.continuous.measurable).mul
      (continuous_dissipation R).measurable).div
      ((R.regular.continuous.measurable.add measurable_const).pow_const 2)
  obtain ⟨B,hB⟩ := H.bound e hu h hc hi
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (Eventually.of_forall (H.cost_sign η 0))).mp
  have hc' (n : ℕ) := H.cost_reg h hc (ha n)
  apply ne_of_lt
  calc
    _ ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal (cost R η (a n) x)) atTop ∂d.volume := by
      apply lintegral_mono
      intro x
      by_cases hx : R.N x = 0
      · simp [cost,hx]
      have ht : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have ht' : Tendsto (fun n => cost R η (a n) x) atTop (𝓝 (cost R η 0 x)) :=
        tendsto_const_nhds.div ((tendsto_const_nhds.add ht).pow 2) (by simpa using hx)
      exact ((ENNReal.continuous_ofReal.tendsto _).comp ht').liminf_eq.ge
    _ ≤ _ := lintegral_liminf_le' fun n =>
      (hc' n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal B := by
      apply liminf_le_of_frequently_le'
      exact (Eventually.of_forall fun n => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hc' n)
          (Eventually.of_forall (H.cost_sign η (a n)))]
        exact ENNReal.ofReal_le_ofReal (hB _ (ha n))).frequently
    _ < _ := ENNReal.ofReal_lt_top

end Equations
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
