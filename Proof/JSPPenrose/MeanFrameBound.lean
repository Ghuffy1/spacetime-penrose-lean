import JSPPenrose.MeanPointValue

/-! Uniform Euclidean bounds for both directions of every normalized frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Mean
open Twist SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 105000

local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
local notation "G" => Develop.Form SpatialPoint

variable {x y z v : E} {t r : ℝ}

variable {m : ℝ} {w f : E → ℝ} {V U : E → E} {B : E → G}
  (S : ScalarEnd w V B m)

def Matches (J : E ≃L[ℝ] E) (g : G) : Prop := ∀ a b, g (J a) (J b) = ⟪a,b⟫

variable {J : E ≃L[ℝ] E} {g : G}

lemma Matches.pair (h : Matches J g) (u v : E) :
    g u (J v) = ⟪v,J.symm u⟫ := by
  have he := h (J.symm u) v
  rw [J.apply_symm_apply,real_inner_comm] at he
  exact he

lemma near_quadratic (h : ‖g - euclidean E‖ ≤ 1/2) (y : E) :
    |g y y - ‖y‖^2| ≤ 1/2 * ‖y‖^2 := by
  have he := ((g - euclidean E) y).le_opNorm y
  have hh := (g - euclidean E).le_opNorm y
  refine Eq.trans_le ?_ (he.trans ((mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans ?_))
  · rw [sub_apply,sub_apply,Real.norm_eq_abs]
    change |g y y - ‖y‖ ^ 2| = |g y y - ⟪y,y⟫|
    rw [real_inner_self_eq_norm_sq]
  rw [mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

lemma Matches.short (h : Matches J g) (hc : ‖g - euclidean E‖ ≤ 1/2) :
    Short J ∧ Short J.symm := by
  have hs (v : E) := near_quadratic hc (J v)
  have hd (v : E) : ‖v‖ ≤ 2 * ‖J v‖ ∧ ‖J v‖ ≤ 2 * ‖v‖ := by
    specialize hs v
    rw [h,real_inner_self_eq_norm_sq,abs_le] at hs
    constructor <;> nlinarith [norm_nonneg v,norm_nonneg (J v)]
  refine ⟨fun v => (hd v).2,fun y => ?_⟩
  simpa using (hd (J.symm y)).1

include S in
lemma frame_bound :
    ∀ᶠ x in cocompact E, ∃ J, Matches J (B x) ∧ Short J ∧ Short J.symm := by
  filter_upwards [S.frame,(tendsto_iff_norm_sub_tendsto_zero.mp S.rates.limit).eventually_lt_const
    (by norm_num : (0:ℝ) < 1/2)] with x hx hh
  obtain ⟨J,hJ⟩ := hx
  exact ⟨J,hJ,Matches.short hJ hh.le⟩

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
