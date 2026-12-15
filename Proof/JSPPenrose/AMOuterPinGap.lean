import JSPPenrose.AMOuterPinSubsequence
import JSPPenrose.AMOuterSlabBound

/-! A ball with large height lies strictly between the two panels if their separation is too large. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

open Sheets Slab
variable {p y z v : SpatialPoint} {a b u : Field} {e l : I} {r R s t η δ h : ℝ}

def MiddleFree (u : Field) (h η : ℝ) (z : SpatialPoint) :=
  ∃ v ∈ ball z η, 2 < |u v - h|

theorem gap_ball (hη : 0 < η) (hδ : 0 < δ) (hy : y ∈ ball p δ)
    (he : 20 * η ≤ δ) (hm : ∀ z ∈ ball p (2*δ), MiddleFree u h η z)
    (h₁ : 2*δ ≤ r) (h₂ : 2*δ ≤ R)
    (ha : ControlledSlope p r a) (hb : ControlledSlope p R b)
    (hs : |s| = 1) (ht : t ≠ 0) (hzero : b y = 0) (hb' : AffineAlong l b)
    (hg : 100 * η < s * a y) :
    ∃ v ∈ ball p (2*δ), t * b v < 0 ∧ 0 < s * a v ∧ 2 < |u v - h| := by
  let q := if 0 < t then -10*η else 10*η
  let z := y + q • spatialDirection l
  have hq : |q| = 10*η := by
    unfold q
    split
    · rw [neg_mul,abs_neg,abs_of_pos (by positivity)]
    · exact abs_of_pos (by positivity)
  have hz : dist z y = 10*η := by
    rw [dist_eq_norm,show z-y = q • spatialDirection l by unfold z; abel,norm_smul,
      direction_unit,mul_one,Real.norm_eq_abs,hq]
  have hz' : z ∈ ball p (2*δ) := by
    rw [mem_ball]
    linarith only [dist_triangle z y p,hz,mem_ball.mp hy,he,hη]
  obtain ⟨v,hv,hh⟩ := hm z hz'
  have hv' : dist v y ≤ 11*η := by linarith only [dist_triangle v z y,hz,mem_ball.mp hv]
  have hv'' : v ∈ ball p (2*δ) := by
    rw [mem_ball]
    linarith only [dist_triangle v y p,hv',mem_ball.mp hy,he,hη]
  have hbr := ball_subset_closedBall (ball_subset_ball h₂ hz')
  have hbl := ball_subset_closedBall (ball_subset_ball h₂ hv'')
  have hab := hb v hbl z hbr
  rw [Real.dist_eq,show b z = q by unfold z; rw [hb',hzero,zero_add],abs_le] at hab
  have hav := ha v (ball_subset_closedBall (ball_subset_ball h₁ hv'')) y
    (ball_subset_closedBall (ball_subset_ball (by linarith : δ ≤ r) hy))
  have hu : s * a y - s * a v ≤ 5 * dist v y := by
    refine (le_abs_self _).trans ?_
    rw [← mul_sub,abs_mul,hs,one_mul,abs_sub_comm,← Real.dist_eq]
    exact hav
  refine ⟨v,hv'',?_,by linarith only [hu,hg,hv',hη],hh⟩
  by_cases ht' : 0 < t
  · rw [show q = -10*η from if_pos ht'] at hab
    exact mul_neg_of_pos_of_neg ht' (by linarith only [hab.2,mem_ball.mp hv,hη])
  · rw [show q = 10*η from if_neg ht'] at hab
    exact mul_neg_of_neg_of_pos (lt_of_le_of_ne (le_of_not_gt ht') ht)
      (by linarith only [hab.1,mem_ball.mp hv,hη])

end Pinning

end JSPPenrose.AMOuter.Curvature
