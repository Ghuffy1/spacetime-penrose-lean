import JSPPenrose.EndJetRay

/-! A linear growth direction of an approximately affine future-pointing map lies near the same cone. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.EndJet
open SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 155000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
variable {x y z v w : E} {r t s ε A C : ℝ}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : E → P}


def deficit (p : P) := ‖p‖ - 2 * p.1

lemma deficit_le (p q : P) : deficit p ≤ deficit q + 3 * ‖p - q‖ := by
  have h : q.1 - p.1 ≤ ‖p-q‖ := by
    rw [norm_sub_rev]
    exact (le_abs_self _).trans (norm_fst_le (q-p))
  unfold deficit
  linarith only [h,norm_le_norm_sub_add p q]

lemma deficit_smul (p : P) (hs : 0 ≤ s) : deficit (s • p) = s * deficit p := by
  simp only [deficit,norm_smul,Prod.smul_fst,smul_eq_mul,Real.norm_of_nonneg hs]
  ring

lemma cone_slope {f : ℝ → P} {p : P}
    (hc : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ 2 * (f t).1)
    (h : ∀ t : ℝ, 0 ≤ t → ‖f t - t • p - f 0‖ ≤ A * t) :
    deficit p ≤ 3 * A := by
  by_contra! hg
  have ht' := (tendsto_id.atTop_mul_const (sub_pos.mpr hg)).eventually
    (eventually_gt_atTop (3 * ‖f 0‖))
  obtain ⟨t,ht,hg'⟩ := ((eventually_gt_atTop 0).and ht').exists
  change 3 * ‖f 0‖ < t * (deficit p - 3*A) at hg'
  have he := deficit_le (t • p) (f t)
  rw [deficit_smul _ ht.le,norm_sub_rev] at he
  have hc' : deficit (f t) ≤ 0 := sub_nonpos.mpr (hc t ht.le)
  linarith only [he,hc',h t ht.le,norm_le_norm_sub_add (f t - t • p) (f 0),hg']

lemma two_sides {p q : P} (hp : deficit p ≤ A) (hq : deficit (-q) ≤ A)
    (h : ‖p-q‖ ≤ C) : ‖p‖ ≤ A + 2*C := by
  have he := deficit_le (-p) (-q)
  rw [neg_sub_neg,norm_sub_rev] at he
  have hd : deficit p + deficit (-p) = 2 * ‖p‖ := by
    simp only [deficit,norm_neg,Prod.fst_neg]
    ring
  linarith only [hd,he,hp,hq,h,norm_nonneg (p-q)]

end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
