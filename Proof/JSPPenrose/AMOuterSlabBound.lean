import JSPPenrose.AMOuterSlabObstruct
import JSPPenrose.AMOuterSlabMaximum

/-! Uniform control of heights between nearly parallel level disks. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

namespace Slab
open Sheets

variable {G H A : V₂} {X Y Z : V₁} {D : Background}
    {p z y : SpatialPoint} {e : I} {d : SpatialPoint →L[ℝ] ℝ}
    {a b u f χ : Field} {ν M ρ δ s h t k W β : ℝ}

theorem height_bound (ha : Cap p univ d δ ρ a) (hb : Cap p univ d δ ρ b)
    (hρ : 0 < ρ) (hδ : δ ≤ 1/4) (hρδ : ρ ≤ δ)
    (hf : ∀ R, 0 < R → R ≤ δ → ∀ y : SpatialPoint, ‖y‖ ≤ 2 →
      |d y| ≤ δ → Favorable D p d M R y)
    (hu : ∀ z ∈ closedBall p (2*ρ), Lower D u ν M z)
    (hcap : ∀ z ∈ closedBall p (2*ρ), a z = 0 ∨ b z = 0 → u z ≤ h)
    (hz : z ∈ ball p (ρ/2)) (ha' : a z < 0) (hb' : 0 < b z) :
    u z ≤ h+2*ρ := by
  have hh : rim p d ρ z * (u z - h) ≤ ρ^3 := by
    by_contra! he
    have hc := compact_clipped ha hb
    have hcont : ContinuousOn u (clipped p d ρ a b) :=
      fun v hv => (hu _ hv.1).reg.smooth.continuousAt.continuousWithinAt
    have hr : Continuous (rim p d ρ) := continuous_const.sub (saddle_smooth p d).continuous
    have hz' : z ∈ clipped p d ρ a b := interior_subset
      (inner_clipped ha hb (ball_subset_ball (half_le_self hρ.le) hz) hρ ha' hb')
    obtain ⟨y,hy,t,hp,hmax,hm⟩ := locate hc hcont hr
      (fun _ hy => sub_nonneg.mpr hy.2.2.2) (by positivity) hz' he
        (clip_interior ha hb hρ hδ hcap)
    exact (hu y hy.1).no_contact hρ hρδ hy.1 (clipped_thin ha hb hy) hf hm hmax hp
  have hp : ρ^2/2 ≤ rim p d ρ z := by
    rw [rim,saddle]
    rw [mem_ball,dist_eq_norm] at hz
    nlinarith only [sq_nonneg (d (z-p)),sq_nonneg ρ,pow_le_pow_left₀
      (norm_nonneg (z-p)) hz.le 2]
  have hp' := (show 0 < ρ^2/2 by positivity).trans_le hp
  have ht := mul_le_mul_of_nonneg_right hp hρ.le
  apply le_of_mul_le_mul_left _ hp'
  linarith only [ht,hh]

def DoubleLower (D : Background) (u : Field) (ν M : ℝ) (z : SpatialPoint) :=
  Lower D u ν M z ∧ Lower D (fun y => -u y) ν M z

theorem slab_radius (hD : Normalized D p) (he : |d (spatialDirection e)| = 1) (M : ℝ) :
    ∃ δ > (0:ℝ), ∀ ρ, 0 < ρ → ρ ≤ δ → ∀ (a b u : Field) (ν h : ℝ),
      Cap p univ d δ ρ a → Cap p univ d δ ρ b →
      (∀ z ∈ closedBall p (2*ρ), DoubleLower D u ν M z) →
      (∀ z ∈ closedBall p (2*ρ), a z = 0 ∨ b z = 0 → |u z - h| ≤ 1) →
      ∀ z ∈ ball p (ρ/2), a z < 0 → 0 < b z → |u z - h| ≤ 2 := by
  obtain ⟨d',hd',hf⟩ := strict_slab hD he M
  let δ := min d' (1/4)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ 1/4 := min_le_right _ _
  have hδ' : δ ≤ d' := min_le_left _ _
  have hf' : ∀ R, 0 < R → R ≤ δ → ∀ y : SpatialPoint, ‖y‖ ≤ 2 →
      |d y| ≤ δ → Favorable D p d M R y :=
    fun R hR hr y hy hq => hf R hR (hr.trans hδ') y hy (hq.trans hδ')
  refine ⟨δ,hδ,?_⟩
  intro ρ hρ hρδ a b u ν h ha hb hu hcap z hz ha' hb'
  have h₁ := height_bound ha hb hρ hd hρδ hf' (fun y hy => (hu y hy).1)
    (h:=h+1) (fun y hy h₀ => by linarith only [(abs_le.mp (hcap y hy h₀)).2]) hz ha' hb'
  have h₂ := height_bound ha hb hρ hd hρδ hf' (fun y hy => (hu y hy).2)
    (h:=-h+1) (fun y hy h₀ => by linarith only [(abs_le.mp (hcap y hy h₀)).1]) hz ha' hb'
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,hd,hρδ]

end Slab

end Pinning

end JSPPenrose.AMOuter.Curvature
