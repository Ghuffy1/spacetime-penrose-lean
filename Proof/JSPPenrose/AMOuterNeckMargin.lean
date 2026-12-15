import JSPPenrose.AMOuterNeckLimit

/-! Uniform expansion bound along the small quadratic neck wall. -/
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
open FixedProfileJet.Exterior FixedProfileJet.ExhaustionData.SupportGap

theorem neck_margin (hg : ContDiffAt ℝ ∞ g p) (hG : g p = 1) (hK : ContinuousAt K p)
    (s k : ℝ) (he : |d (spatialDirection e)| = 1) :
    ∃ δ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ → ∀ w : SpatialPoint, ‖w‖ ≤ 2 →
      ‖w‖^2 - 8*(d w)^2 = 1 → |d w| ≤ δ →
      Exterior.grad (saddle p d) (p + ρ • w) ≠ 0 ∧
      levelTest g K s (saddle p d) (p + ρ • w) ≤ k := by
  by_contra! h
  let b : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have hb (n : ℕ) : 0 < b n := by unfold b; positivity
  have hl : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose r hp hs v hv ha hd hf using fun n => h (b n) (hb n)
  have hr := squeeze_zero (fun n => (hp n).le) hs hl
  have ht := squeeze_zero (fun n => abs_nonneg (d (v n))) hd hl
  obtain ⟨w,_,σ,hσ,hw⟩ := (isCompact_closedBall (0:SpatialPoint) 2).tendsto_subseq
    (x:=v) (fun n => mem_closedBall.mpr (by rw [dist_zero_right]; exact hv n))
  have h₁ := (d.continuous.tendsto _).comp hw
  have hz := tendsto_nhds_unique h₁.abs (ht.comp hσ.tendsto_atTop)
  have hdw : d w = 0 := abs_eq_zero.mp hz
  have h₂ := (hw.norm.pow 2).sub ((h₁.pow 2).const_mul 8)
  have heq := tendsto_nhds_unique h₂
    ((tendsto_const_nhds (x:=(1:ℝ))).congr' (Eventually.of_forall fun n => (ha (σ n)).symm))
  rw [hdw] at heq
  have hn : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  obtain ⟨n,hne,hle⟩ := (negative_near_disk hg hG hK s k he hn hdw hw
    (hr.comp hσ.tendsto_atTop) (fun n => hp (σ n))).exists
  exact (hf (σ n) hne).not_ge hle

theorem neck_wall (hg : ContDiffAt ℝ ∞ g p) (hG : g p = 1) (hK : ContinuousAt K p)
    (s k : ℝ) (he : |d (spatialDirection e)| = 1) :
    ∃ ε > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ε → ∀ z ∈ closedBall p (2*ρ),
      saddle p d z = ρ^2 → |d (z-p)| ≤ ε*ρ →
      Exterior.grad (saddle p d) z ≠ 0 ∧ levelTest g K s (saddle p d) z ≤ k := by
  obtain ⟨ε,hε,h⟩ := neck_margin hg hG hK s k he
  refine ⟨ε,hε,?_⟩
  intro ρ hp hr z hz hs hd
  let w := ρ⁻¹ • (z-p)
  have hw : z = p + ρ • w := by
    unfold w
    rw [smul_inv_smul₀ hp.ne',add_sub_cancel]
  rw [hw,saddle_scale] at hs
  rw [hw,add_sub_cancel_left,map_smul,smul_eq_mul,abs_mul,abs_of_pos hp] at hd
  rw [hw]
  apply h ρ hp hr w
  · rw [mem_closedBall,dist_eq_norm,hw,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos hp,mul_comm] at hz
    exact le_of_mul_le_mul_right hz hp
  · exact mul_left_cancel₀ (pow_ne_zero 2 hp.ne') (hs.trans (mul_one _).symm)
  · exact le_of_mul_le_mul_left (hd.trans_eq (mul_comm _ _)) hp

end Sheets

end JSPPenrose.AMOuter.Curvature
