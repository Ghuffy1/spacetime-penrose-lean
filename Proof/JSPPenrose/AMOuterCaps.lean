import JSPPenrose.AMOuterPlates

/-! A smooth limiting patch is close to its tangent plane on all small balls. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Sheets

variable {E : Set SpatialPoint} {B : ℕ → Set SpatialPoint} {p z : SpatialPoint}
    {A C : Seq} {a b c : Field} {x y : ℕ → SpatialPoint}
    {i j u v : ℕ → ℕ} {e l : I} {r R ρ s α δ : ℝ}
    {d : SpatialPoint →L[ℝ] ℝ}

theorem near_linear (h : HasFDerivAt a d p) (h₀ : a p = 0) (hδ : 0 < δ) :
    ∃ R > 0, ∀ z ∈ closedBall p R, |a z - d (z-p)| ≤ δ * dist z p := by
  obtain ⟨R,hR,hz⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.isLittleO.def hδ)
  exact ⟨R,hR,fun z h' => by
    simpa only [Set.mem_setOf_eq,h₀,sub_zero,Real.norm_eq_abs,dist_eq_norm] using hz h'⟩

theorem Plate.scaled (h : Plate p B i e r A a) (s : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall p r, |s * A n z - s * a z| ≤ δ := by
  have hp : 0 < |s| + 1 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.limit (δ/(|s|+1)) (div_pos hδ hp)]
    with n hn z hz
  have hs := hn z hz
  rw [dist_comm,Real.dist_eq,lt_div_iff₀ hp] at hs
  rw [← mul_sub,abs_mul]
  linarith only [hs,abs_nonneg (A n z - a z)]

theorem Plate.caps (h : Plate p B i e r A a)
    (hi : ∀ n, B n ⊆ interior E) (hd : HasFDerivAt (fun z => s * a z) d p)
    (hs : s ≠ 0) (hδ : 0 < δ) :
    ∃ R > 0, ∀ ρ, 0 < ρ → ρ ≤ R →
      ∀ᶠ n in atTop, Cap p E d δ ρ (fun z => s * A n z) := by
  obtain ⟨D,hD,hz⟩ := near_linear hd (by simp [h.zero]) (show 0 < δ/4 by positivity)
  have hr := h.pos
  refine ⟨min (r/2) (D/2),by positivity,fun ρ hρ he => ?_⟩
  have hr' : 2 * ρ ≤ r := by linarith [(le_min_iff.mp he).1]
  have hD' : 2 * ρ ≤ D := by linarith [(le_min_iff.mp he).2]
  have ht := closedBall_subset_closedBall (x:=p) hr'
  filter_upwards [h.inside hi,h.regular,h.scaled s (show 0 < δ*ρ/2 by positivity)]
    with n hn hc ha
  refine ⟨continuousOn_const.mul (hc.mono ht),?_,fun z hz hg =>
    hn _ (ht hz) ((mul_eq_zero.mp hg).resolve_left hs)⟩
  intro z h'
  have hz' := hz z (closedBall_subset_closedBall hD' h')
  have hdist := mul_le_mul_of_nonneg_left (mem_closedBall.mp h') hδ.le
  have ht' := abs_sub_le (s * A n z) (s * a z) (d (z-p))
  linarith only [ht',ha z (ht h'),hz',hdist]

theorem Plate.one_side (h : Plate p B i e r A a)
    (hi : ∀ n, B n ⊆ interior E) (hf : Fills E p)
    (hs : |s| = 1) (hs' : ∃ᶠ n in atTop, 0 < s * A n p) :
    ∀ᶠ z in 𝓝 p, s * a z < 0 → z ∈ interior E := by
  let d := s • fderiv ℝ a p
  have hd : HasFDerivAt (fun z => s * a z) d p := h.smooth.diff.hasFDerivAt.const_mul s
  have he : |d (spatialDirection e)| = 1 := by
    change |s * pd e a p| = 1
    rw [h.direction,mul_one,hs]
  have hs0 : s ≠ 0 := abs_pos.mp (by rw [hs]; norm_num)
  obtain ⟨δ,hδ,hfill⟩ := hf d e he
  obtain ⟨D,hD,hc⟩ := h.caps hi hd hs0 hδ
  let ρ := min D δ
  have hρ := lt_min hD hδ
  have hn := hc ρ hρ (min_le_left _ _)
  obtain ⟨m,hp,hm⟩ := (hs'.and_eventually hn).exists
  have hcont := hm.cont.continuousAt (closedBall_mem_nhds p (by positivity))
  filter_upwards [hcont.eventually (lt_mem_nhds hp),ball_mem_nhds p hρ,
    closedBall_mem_nhds p h.pos] with z hz hzr hzt
  intro ha
  obtain ⟨n,hb,hh⟩ := (hn.and ((tendsto_const_nhds (x:=s)).mul
    (h.limit.tendsto_at hzt) |>.eventually (gt_mem_nhds ha))).exists
  exact hfill ρ hρ (min_le_right _ _) _ _ hb hm _ hzr hh hz

end Sheets

end JSPPenrose.AMOuter.Curvature
