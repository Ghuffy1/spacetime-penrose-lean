import JSPPenrose.TwistCutTest

/-! Removal of the inner cutoff by dominated convergence on the original manifold. -/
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

omit [T2Space X] in
lemma measurable_error (R : Potentials d) (h : Continuous η) (a : ℝ) :
    Measurable (error R η a) := by
  have hd : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun x => mvfderiv (I := 𝓡∂ 3) R.N x (current R x)) :=
    fun x => (R.regular x).mvfderiv (current_reg R x) (by simp)
  have ht := (rise_smooth a).continuous_deriv (by simp)
  exact (h.measurable.mul (R.regular.continuous.measurable.mul
    (ht.comp R.regular.continuous).measurable)).mul
    (hd.continuous.measurable.div (R.regular.continuous.pow 2).measurable)

lemma domination (R : Potentials d) (hr : ∀ x, η x ∈ Icc (0:ℝ) 1)
    (hi : LocallyIntegrable (defect R) d.volume) (hc : HasCompactSupport η) :
    ∃ M : X → ℝ, Integrable M d.volume ∧
      ∀ a : ℝ, 0 < a → ∀ x, ‖error R η a x‖ ≤ M x := by
  obtain ⟨B,hB,hb⟩ := deriv_bound
  have hm : Integrable ((tsupport η).indicator (defect R)) d.volume :=
    (integrable_indicator_iff (isClosed_tsupport η).measurableSet).mpr
      (hi.integrableOn_isCompact hc)
  refine ⟨_,hm.const_mul B,?_⟩
  intro a ha x
  by_cases hx : x ∈ tsupport η
  · rw [indicator_of_mem hx,Real.norm_eq_abs,error,abs_mul,abs_div,abs_of_nonneg (sq_nonneg (R.N x)),
      abs_mul,abs_of_nonneg (hr x).1]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left
      (abs_nonneg _) (hr x).2).trans (hb a ha _)) (defect_nonneg R x)
  simp [indicator_of_notMem hx,error,image_eq_zero_of_notMem_tsupport hx]

theorem remove (R : Potentials d) (h : Continuous η) (hr : ∀ x, η x ∈ Icc (0:ℝ) 1)
    (hi : LocallyIntegrable (defect R) d.volume) (hc : HasCompactSupport η) :
    (∀ a : ℝ, 0 < a → Integrable (error R η a) d.volume) ∧
    Tendsto (fun a => ∫ x, error R η a x ∂d.volume) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨M,hM,hm⟩ := domination R hr hi hc
  have hme (a) := (measurable_error R h a).aestronglyMeasurable (μ := d.volume)
  refine ⟨fun a ha => hM.mono' (hme a) (Eventually.of_forall (hm a ha)),?_⟩
  have he (x) : Tendsto (fun a => error R η a x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    rcases le_or_gt (R.N x) 0 with hn|hn
    · filter_upwards [self_mem_nhdsWithin] with a ha
      simp [error,(rise_zero ha (lt_of_le_of_lt hn ha)).deriv_eq]
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (half_pos hn))] with a ha h'
    simp [error,(rise_one ha (by linarith : 2 * a < R.N x)).deriv_eq]
  have hb : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᵐ x ∂d.volume, ‖error R η a x‖ ≤ M x :=
    by
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact Eventually.of_forall (hm _ ha)
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence M
    (Eventually.of_forall hme) hb hM (Eventually.of_forall he)

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
