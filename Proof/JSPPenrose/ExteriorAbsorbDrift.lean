import JSPPenrose.ExteriorSlopeFar

/-! Linear drift estimates on a ball selected by the gradient maximum. The drift term is absorbed at every subscale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology

theorem absorb_drift {r s H A B : ℝ} (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r)
    (hH : 0 ≤ H) (hb : 0 < B) (hx : r/2*A ≤ 2*s*H)
    (hg : H ≤ 2010 * (4*B/r^2/s^2 + (1/r^4 + H/(10000*r))) * s) :
    A ≤ 20000 * (4*B+1) / r^3 := by
  have h₁ : s^2 * (1/r^4) ≤ 1/r^2 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hsr 2) (by positivity)).trans_eq ?_
    field_simp
  have h₂ : s^2*(H/(10000*r)) ≤ s*H/10000 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left hsr (by positivity : 0 ≤ 10000*s*H)]
  have h₃ : s * (2010 * (4*B/r^2/s^2 + (1/r^4 + H/(10000*r))) * s) =
      2010 * (4*B/r^2 + s^2*(1/r^4) + s^2*(H/(10000*r))) := by field_simp; ring
  have h₄ := mul_le_mul_of_nonneg_left hg hs.le
  rw [h₃] at h₄
  have h₅ : r*A ≤ 20000*(4*B/r^2+1/r^2) := by
    linarith only [hx,h₁,h₂,h₄,show 0 < 4*B/r^2 by positivity,show 0 < 1/r^2 by positivity]
  apply (le_div_iff₀ (by positivity : 0 < r^3)).mpr
  have hh := mul_le_mul_of_nonneg_right h₅ (sq_nonneg r)
  field_simp at hh
  linarith only [hh]

theorem drift_bound {r t M H : ℝ} (hr : 0 < r) (ht : r ≤ 2*t)
    (hm : 0 ≤ M) (hh : M ≤ 2*H) :
    (1/100000:ℝ) * (1/t^4 + M/t) ≤ 1/r^4 + H/(10000*r) := by
  have ht₀ := show 0 < t by linarith only [ht,hr]
  have hH := show 0 ≤ H by linarith only [hm,hh]
  rw [mul_add]
  apply add_le_add
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_le_pow_left₀ hr.le ht 4,show 0 ≤ t^4 by positivity]
  rw [← mul_div_assoc,div_le_div_iff₀ ht₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh hr.le,
    mul_le_mul_of_nonneg_right ht hH,mul_nonneg ht₀.le hH]

end JSPPenrose.FixedProfileJet.Exterior
