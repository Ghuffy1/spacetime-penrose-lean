import JSPPenrose.NullSlabStretch

/-! Smooth compact tests adapted to the thin direction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace NullEnd.Slab
open Asymptotics Module Bornology RestCorrection
open scoped RealInnerProductSpace
local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "𝓕" => cocompact SpatialPoint
local notation "D" => fderiv ℝ
variable {a b c w x y : E} {f g h : E → ℝ} {s t C : ℝ}
    {B : OrthonormalBasis I ℝ E}

def test (w : E) (t : ℝ) : E → ℝ := cut.fn ∘ stretch w t

lemma test_reg (w : E) (t : ℝ) : ContDiff ℝ ∞ (test w t) :=
  cut.smooth.comp (stretch w t).contDiff

lemma test_compact (w : E) (ht : 1 ≤ t) : HasCompactSupport (test w t) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) (t^4*3))
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact (stretch_size w ht x).trans (mul_le_mul_of_nonneg_left
    (le_of_not_ge (fun h => hx (cut_outer h))) (by positivity))

lemma test_le (w : E) (t : ℝ) (x : E) : ‖test w t x‖ ≤ 1 :=
  (Real.norm_of_nonneg (cut_nonneg (stretch w t x))).le.trans (cut_le _)

lemma test_flat (w x : E) : ∀ᶠ t in atTop, test w t x = 1 ∧ D (test w t) x = 0 := by
  filter_upwards [(stretch_limit w x).norm.eventually (gt_mem_nhds
    (by norm_num : ‖(0 : E)‖ < 2))] with t ht
  have he : test w t =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [((stretch w t).continuous.norm.continuousAt (x:=x)).eventually
      (gt_mem_nhds ht)] with y hy
    exact cut_inner (le_of_lt hy)
  exact ⟨he.self_of_nhds,he.fderiv_eq.trans (fderiv_const_apply _)⟩

lemma test_deriv (w : E) (t : ℝ) (x a : E) :
    D (test w t) x a = D cut.fn (stretch w t x) (stretch w t a) := by
  rw [test,fderiv_comp x (cut.smooth.differentiable (by simp) _) ((stretch w t).differentiableAt),
      ContinuousLinearMap.fderiv]
  rfl

lemma cut_norm : ∃ C > (0:ℝ), ∀ w t x a, D (test w t) x a ≠ 0 →
    ‖stretch w t x‖ ≤ 3 ∧ ‖D (test w t) x a‖ ≤ C * ‖stretch w t a‖ := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E) 3).exists_bound_of_continuousOn
    (cut.smooth.continuous_fderiv (by simp)).continuousOn
  refine ⟨max 1 C,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro w t x a
  rw [test_deriv]
  intro hn
  have hx : stretch w t x ∈ closedBall (0:E) 3 := by
    by_contra h
    rw [fderiv_of_notMem_tsupport ℝ (mt (@cut_support _) h)] at hn
    exact hn rfl
  exact ⟨by simpa using hx,((D cut.fn (stretch w t x)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hC _ hx).trans (le_max_right _ _)) (norm_nonneg _))⟩

end NullEnd.Slab

end JSPPenrose.FixedProfileJet.ExhaustionData
