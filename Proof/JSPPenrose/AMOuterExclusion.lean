import JSPPenrose.AMOuterBlend
import JSPPenrose.AMOuterMaxJet
import JSPPenrose.AMOuterWeighted

/-! Exclusion of nonzero limiting jets at local maxima of the weighted angle-curvature expression. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def actualLog (h d : Seq) : Seq :=
  fun n p => Real.log (d n p) + correctionLog h n p

def weightedTest (h d : Seq) (v : ℕ → V₁) (e : ℕ → ℝ) (c : Seq) : Seq :=
  test h d v (fun n p => tilt (blend (e n) (actualLog h d n p)))
    (fun n p => c n p * weight (e n) (actualLog h d n p))

def baseBlend (e : ℕ → ℝ) (d : Seq) (n : ℕ) := blend (e n) (Real.log (d n 0))

variable {R : Coefficients} {h d : Seq} {v : ℕ → V₁} {a : ℕ → ℝ}
    {A B : V₂} {T : V₃} {y w : V₁} {l : ℝ}
variable {c : Seq} {e : ℕ → ℝ} {b : ℝ}

theorem J₂.tilt {f : Seq} (hf : J₂ f b 0 0) :
    J₂ (fun n p => Curvature.tilt (f n p)) (Curvature.tilt b) 0 0 := by
  have hs := (J₂.fixed 1).sub hf
  have ht := (J₂.fixed 3).mul (hs.mul hs)
  simp only [smul_zero,sub_zero,add_zero,show ot 0 0 = 0 by ext; simp [ot]] at ht
  simpa only [Curvature.tilt,sq] using ht

theorem Gauge.exclude (G : Gauge R h d v a A T y B w l)
    (hn : 0 < d₂ A A + d₁ y y + d₂ B B + d₃ T T)
    (hz : ∀ᶠ n in atTop, ∀ i, der h i n 0 = 0)
    (hc : J₂ c 1 0 0) (he : Lim e 0) (hp : ∀ᶠ n in atTop, 0 < e n)
    (hb : Lim (baseBlend e d) b)
    (hm : ∀ᶠ n in atTop, IsLocalMax (weightedTest h d v e c n) 0) : False := by
  have h0 : ∀ᶠ n in atTop, logAngle h d n 0 = 0 := by
    filter_upwards [hz] with n hn
    simp [logAngle,logCtr,correctionLog,stretch,hn]
  have hs : ∀ᶠ n in atTop, 0 ≤ baseBlend e d n ∧ baseBlend e d n ≤ 1 ∧ 0 < e n :=
    hp.mono fun _ h => ⟨blend_nonneg h _,blend_le_one h _,h⟩
  have hb0 := ge_of_tendsto hb (hs.mono fun _ h => h.1)
  have hb1 := le_of_tendsto hb (hs.mono fun _ h => h.2.1)
  have hw : b = 1 ∨ l = 0 := or_iff_not_imp_right.mpr (blend_switch G.dl he hb)
  have ht := (G.logangle.fraction hb he).tilt
  have hu := G.logangle.scale h0 hb he hs
  have hu' : JL (center R)
      (fun n p => c n p * scale (baseBlend e d n) (e n) (logAngle h d n p))
      1 ((-b) • y) (b * (d₂ A A + d₁ y y) + b^2 * d₁ y y) := by
    refine ((hc.mul hu).lap G.coeff).rewrite (by simp) (by simp) ?_
    have he : tr ((-b) • B + b^2 • ot y y) =
        -b * tr B + b^2 * d₁ y y := by
      unfold tr
      rw [d₂_add_left,d₂_smul_left,d₂_smul_left,show d₂ (ot y y) eye = _ from tr_ot y y]
    have hx (x : V₁) : ot 0 x = 0 := by ext; simp [ot]
    have hy (x : V₁) : ot x 0 = 0 := by ext; simp [ot]
    simp only [one_smul,zero_add,hx,hy,add_zero,he,G.jacobi_trace]
    ring
  have ht' : JL (center R) _ (tilt b) 0 0 :=
    (ht.lap G.coeff).rewrite rfl rfl (by simp [tr_exp])
  obtain ⟨_,x,k,hj,hk⟩ := G.test ht' hw hu'
  have hmax := hj.max G.coeff
  specialize hmax (by
    filter_upwards [hm,hp] with n hm' hn
    filter_upwards [hm'] with z hz'
    have ht0 (p : SpatialPoint) :
        Real.log (d n 0) + logAngle h d n p = actualLog h d n p := by
      unfold logAngle actualLog logCtr; ring
    change weightedTest h d v e c n z ≤ weightedTest h d v e c n 0 at hz'
    have hz'' := div_le_div_of_nonneg_right hz' (weight_pos (e n) (Real.log (d n 0))).le
    simp only [baseBlend,Curvature.test,Curvature.tilted,fraction_blend hn,scale_weight hn,ht0]
    unfold weightedTest Curvature.test Curvature.tilted at hz''
    convert hz'' using 1 <;> ring)
  have hpos := G.strict hb0 hb1 hw hn
  rw [hmax.1,d₁_comm,d₁_zero] at hk
  linarith only [hk,hpos,hmax.2]

end JSPPenrose.AMOuter.Curvature
