import JSPPenrose.AMOuterPlates
import JSPPenrose.AMOuterSaddle

/-! Clipping a quadratic sublevel by two continuous interior caps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Sheets

open FixedProfileJet Matrix
open scoped Matrix.Norms.Elementwise
variable {p z w : SpatialPoint} {d : SpatialPoint →L[ℝ] ℝ}
    {e : SpatialIndex} {s k ρ δ : ℝ} {g K : TensorField}
open FixedProfileJet.Exterior
variable {f a b : Field} {E : Set SpatialPoint}

def clipped (p : SpatialPoint) (d : SpatialPoint →L[ℝ] ℝ) (ρ : ℝ) (a b : Field) :
    Set SpatialPoint :=
  {z | z ∈ closedBall p (2*ρ) ∧ a z ≤ 0 ∧ 0 ≤ b z ∧ saddle p d z ≤ ρ^2}

theorem compact_clipped (ha : Cap p E d δ ρ a) (hb : Cap p E d δ ρ b) :
    IsCompact (clipped p d ρ a b) := by
  have hc : IsClosed (closedBall p (2*ρ) ∩ a ⁻¹' Iic 0) :=
    ha.cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  have hd : IsClosed ((closedBall p (2*ρ) ∩ a ⁻¹' Iic 0) ∩ b ⁻¹' Ici 0) :=
    (hb.cont.mono inter_subset_left).preimage_isClosed_of_isClosed hc isClosed_Ici
  refine (isCompact_closedBall p (2*ρ)).of_isClosed_subset ?_ (fun z h => h.1)
  rw [show clipped p d ρ a b = ((closedBall p (2*ρ) ∩ a ⁻¹' Iic 0) ∩
    b ⁻¹' Ici 0) ∩ saddle p d ⁻¹' Iic (ρ^2) by ext; simp [clipped,and_assoc]]
  exact hd.inter (isClosed_Iic.preimage (saddle_smooth p d).continuous)

theorem clipped_thin (ha : Cap p E d δ ρ a) (hb : Cap p E d δ ρ b)
    (hz : z ∈ clipped p d ρ a b) : |d (z-p)| ≤ δ*ρ := by
  have h₁ := (abs_le.mp (ha.close z hz.1)).1
  have h₂ := (abs_le.mp (hb.close z hz.1)).2
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,hz.2.1,hz.2.2.1]

theorem no_truncation (ha : Cap p E d δ ρ a) (hb : Cap p E d δ ρ b)
    (hz : z ∈ clipped p d ρ a b) (hρ : 0 < ρ) (hδ : δ ≤ 1/4) : z ∈ ball p (2*ρ) := by
  have hd := (clipped_thin ha hb hz).trans (mul_le_mul_of_nonneg_right hδ hρ.le)
  have he := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at he
  have hs := hz.2.2.2
  rw [saddle] at hs
  rw [mem_ball,dist_eq_norm]
  nlinarith [sq_pos_of_pos hρ]

theorem caps_near (ha : Cap p E d δ ρ a) (hb : Cap p E d δ ρ b)
    (hz : z ∈ ball p (2*ρ)) (h₁ : a z < 0) (h₂ : 0 < b z) :
    ∀ᶠ u in 𝓝 z, saddle p d u ≤ ρ^2 → u ∈ clipped p d ρ a b := by
  have hc : closedBall p (2*ρ) ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  filter_upwards [hc,(ha.cont.continuousAt hc).eventually (ge_mem_nhds h₁),
    (hb.cont.continuousAt hc).eventually (le_mem_nhds h₂)] with u hu h₃ h₄ hs
  exact ⟨hu,h₃,h₄,hs⟩

theorem inner_clipped (ha : Cap p E d δ ρ a) (hb : Cap p E d δ ρ b)
    (hz : z ∈ ball p ρ) (hρ : 0 < ρ) (h₁ : a z < 0) (h₂ : 0 < b z) :
    z ∈ interior (clipped p d ρ a b) := by
  have h := caps_near ha hb (ball_subset_ball (by linarith : ρ ≤ 2*ρ) hz) h₁ h₂
  have hs : saddle p d z < ρ^2 := by
    rw [mem_ball,dist_eq_norm] at hz
    rw [saddle]
    nlinarith [norm_nonneg (z-p),sq_nonneg (d (z-p))]
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [h,(saddle_smooth p d).continuous.continuousAt.eventually (ge_mem_nhds hs)]
    with u hu hh using hu hh

end Sheets

end JSPPenrose.AMOuter.Curvature
