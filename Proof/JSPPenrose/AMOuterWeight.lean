import JSPPenrose.AMOuterElementaryJet

/-! A bounded angle weight that interpolates to the steep-gradient regime. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def denom (b e t : ℝ) : ℝ := 1 + b * (Real.exp (e * t) - 1)
def fraction (b e t : ℝ) : ℝ := b * Real.exp (e * t) * (denom b e t)⁻¹
def scale (b e t : ℝ) : ℝ := Real.exp (-(Real.log (denom b e t) / e))

theorem denom_pos {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) (e t : ℝ) :
    0 < denom b e t := by
  unfold denom
  rcases hb.eq_or_lt with rfl|h
  · simp
  · linarith only [hu,mul_pos h (Real.exp_pos (e * t))]

theorem scale_zero (b e : ℝ) : scale b e 0 = 1 := by simp [scale,denom]
theorem fraction_zero (b e : ℝ) : fraction b e 0 = b := by simp [fraction,denom]

theorem scale_der {b e : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) (he : 0 < e) (t : ℝ) :
    HasDerivAt (scale b e) (0 - fraction b e t * scale b e t) t := by
  have hx := ((hasDerivAt_id' t).const_mul e).exp
  have hy := ((hx.sub_const 1).const_mul b).const_add 1
  have hz := (hy.log (denom_pos hb hu e t).ne').div_const e
  convert hz.neg.exp using 1
  · rfl
  unfold fraction scale denom
  simp only [Pi.neg_apply]
  field_simp
  ring

variable {f : Seq} {x : V₁} {M : V₂} {b e : ℕ → ℝ} {c : ℝ}

theorem J₂.fraction (hf : J₂ f 0 x M) (hb : Lim b c) (he : Lim e 0) :
    J₂ (fun n z => Curvature.fraction (b n) (e n) (f n z)) c 0 0 := by
  have ht := ((J₂.const he).zero_mul hf).exp
  have hs := (J₂.const hb).mul ht
  have hk := (J₂.fixed 1).add ((J₂.const hb).mul (ht.sub (J₂.fixed 1)))
  have hp : J₂ (fun n z => denom (b n) (e n) (f n z)) 1 0 0 := by
    refine hk.rewrite (by simp) (by simp) ?_
    ext; simp [ot]
  refine (hs.mul (hp.inv one_ne_zero)).rewrite (by simp) (by simp) ?_
  ext; simp [ot]

theorem J₂.scale (hf : J₂ f 0 x M) (hz : ∀ᶠ n in atTop, f n 0 = 0)
    (hb : Lim b c) (he : Lim e 0) (h : ∀ᶠ n in atTop, 0 ≤ b n ∧ b n ≤ 1 ∧ 0 < e n) :
    J₂ (fun n z => Curvature.scale (b n) (e n) (f n z)) 1 ((-c) • x)
      ((-c) • M + c^2 • ot x x) := by
  let u : Seq := fun n z => Curvature.scale (b n) (e n) (f n z)
  let t : Seq := fun n z => Curvature.fraction (b n) (e n) (f n z)
  have hu : Reg u := by
    filter_upwards [hf.reg,h] with n hn hk
    filter_upwards [hn] with p hp
    have hl : ContDiffAt ℝ ∞ (fun z => denom (b n) (e n) (f n z)) p :=
      contDiffAt_const.add (contDiffAt_const.mul ((contDiffAt_const.mul hp).exp.sub contDiffAt_const))
    exact (((hl.log (denom_pos hk.1 hk.2.1 _ _).ne').div_const _).neg).exp
  have hl : Lim (fun n => u n 0) 1 := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz] with n hn
    simp [u,hn,scale_zero]
  have hd : ∀ᶠ n in atTop, ∀ᶠ z in 𝓝 (0 : SpatialPoint), HasDerivAt
      (Curvature.scale (b n) (e n)) (0 - t n z * u n z) (f n z) :=
    h.mono fun n hn => Eventually.of_forall fun z => scale_der hn.1 hn.2.1 hn.2.2 _
  have ht : J₁ t c 0 := (hf.fraction hb he).toJ₁
  have hm : J₁ u 1 ((-c) • x) := by
    refine hf.toJ₁.unary (φ:=fun n => Curvature.scale (b n) (e n))
      (r:=fun n => 0 - t n 0 * u n 0) hu hl (hd.mono fun _ hn => hn.self_of_nhds) ?_
    simpa only [zero_sub,mul_one] using (tendsto_const_nhds (x:=(0:ℝ))).sub (ht.val.mul hl)
  refine hf.unary (φ:=fun n => Curvature.scale (b n) (e n)) (d:=fun n z => 0 - t n z * u n z)
    hu hl hd ?_
  refine ((J₁.fixed 0).sub (ht.mul hm)).rewrite (by simp) ?_
  ext; simp; ring

end JSPPenrose.AMOuter.Curvature
