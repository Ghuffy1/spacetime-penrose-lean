import JSPPenrose.AMOuterWeight

/-! Global angle weight and the rescaling identities for its logarithmic argument. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def blend (e s : ℝ) : ℝ := Real.exp (e*s) / (e + Real.exp (e*s))
def weight (e s : ℝ) : ℝ := Real.exp (-(Real.log (e + Real.exp (e*s)) / e))

theorem blend_nonneg {e : ℝ} (he : 0 < e) (s : ℝ) : 0 ≤ blend e s := by
  unfold blend; positivity

theorem blend_le_one {e : ℝ} (he : 0 < e) (s : ℝ) : blend e s ≤ 1 := by
  unfold blend; exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left he.le)

theorem weight_pos (e s : ℝ) : 0 < weight e s := Real.exp_pos _

theorem weight_floor {e s : ℝ} (he : 0 < e) (hs : s ≤ 0) :
    weight e 0 ≤ weight e s := by
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
    (add_le_add_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs he.le)) _)) he.le)

theorem weight_ceiling {e : ℝ} (he : 0 < e) (s : ℝ) :
    weight e s ≤ Real.exp (-(Real.log e / e)) :=
  Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
    (Real.log_le_log he (le_add_of_nonneg_right (Real.exp_pos _).le)) he.le))

theorem denom_eq {e : ℝ} (he : 0 < e) (s t : ℝ) :
    denom (blend e s) e t = (e + Real.exp (e * (s+t))) / (e + Real.exp (e*s)) := by
  unfold denom blend
  rw [mul_add,Real.exp_add]
  field_simp
  ring

theorem fraction_blend {e : ℝ} (he : 0 < e) (s t : ℝ) :
    fraction (blend e s) e t = blend e (s+t) := by
  rw [fraction,denom_eq he]
  unfold blend
  rw [mul_add,Real.exp_add]
  field_simp

theorem scale_weight {e : ℝ} (he : 0 < e) (s t : ℝ) :
    scale (blend e s) e t = weight e (s+t) / weight e s := by
  rw [scale,denom_eq he,Real.log_div (by positivity) (by positivity)]
  unfold weight
  rw [← Real.exp_sub]
  congr 1
  ring

theorem blend_switch {e d : ℕ → ℝ} {b l : ℝ} (hd : Lim d l) (he : Lim e 0)
    (hs : Lim (fun n => blend (e n) (Real.log (d n))) b) (hn : l ≠ 0) : b = 1 := by
  have ht := (he.mul (hd.log hn)).rexp
  rw [zero_mul,Real.exp_zero] at ht
  have hz := ht.div (he.add ht) (by simp)
  rw [zero_add,div_one] at hz
  exact tendsto_nhds_unique hs hz

end JSPPenrose.AMOuter.Curvature
