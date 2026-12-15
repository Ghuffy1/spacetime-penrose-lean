import JSPPenrose.AMOuterWeightOrder

/-! Normalization of the first unbounded derivative and the derivative above it. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

def zoom (E H : ℝ) := (Real.sqrt (1+E+Real.sqrt H))⁻¹

variable {E H t : ℝ}

theorem zoom_positive (h : 0 ≤ E) (H : ℝ) : 0 < zoom E H := by
  unfold zoom; positivity

theorem zoom_identity (h : 0 ≤ E) (H : ℝ) :
    zoom E H ^ 2 * (1+E+Real.sqrt H) = 1 := by
  rw [zoom,inv_pow,Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]

theorem zoom_low (h : 0 ≤ E) (H : ℝ) : zoom E H ^ 2 * E ≤ 1 := by
  rw [← zoom_identity h H]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith [Real.sqrt_nonneg H]

theorem zoom_high (h : 0 ≤ E) (k : 0 ≤ H) : zoom E H ^ 4 * H ≤ 1 := by
  have hi : zoom E H ^ 2 * Real.sqrt H ≤ 1 := by
    rw [← zoom_identity h H]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _); linarith
  have hs := pow_le_pow_left₀ (by positivity) hi 2
  rw [mul_pow,Real.sq_sqrt k,← pow_mul,one_pow] at hs
  exact hs

theorem zoom_lower (h : 1 ≤ E) (k : 0 ≤ H) : 1/8 ≤ zoom E H ^ 4 * (E^2+H) := by
  have ha := congrArg (fun a : ℝ => a^2) (zoom_identity (show 0 ≤ E by linarith) H)
  have he : (1+E+Real.sqrt H)^2 ≤ 8*(E^2+H) := by
    have h' : (1+E+Real.sqrt H)^2 ≤ (2*E+Real.sqrt H)^2 := by
      apply pow_le_pow_left₀ (by positivity); linarith
    linarith only [h',sq_nonneg (2*E-Real.sqrt H),Real.sq_sqrt k,k]
  linarith only [ha,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ zoom E H ^ 4)]

theorem single_lower {k : ℕ} (h : 0 < t) (hl : E ^ 2 ≤ H) (hh : t^(2*k) * H ≤ 1) :
    |t^k * E| ≤ 1 := by
  have hx : (t^k*E)^2 ≤ 1 := by
    rw [mul_pow,← pow_mul,Nat.mul_comm]
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans hh
  exact abs_le.mpr ⟨by linarith only [hx,sq_nonneg (t^k * E + 1)],
    by linarith only [hx,sq_nonneg (t^k * E - 1)]⟩

theorem zoom_scale {F G Y : ℕ → ℝ} (hf : ∀ n, 0 ≤ F n) (hg : ∀ n, 0 ≤ G n)
    (hl : Tendsto F atTop atTop) (hy : Tendsto (fun n => Y n^2 * F n) atTop atTop) :
    ∃ S : Scale, Tendsto (fun n => S n / Y n) atTop (𝓝 0) ∧
      (∀ n, S n ^ 2 * F n ≤ 1) ∧ (∀ n, S n ^ 4 * G n ≤ 1) ∧
      ∀ᶠ n in atTop, 1/8 ≤ S n ^ 4 * (F n^2+G n) := by
  have h1 : Tendsto (fun n => zoom (F n) (G n)) atTop (𝓝 0) := by
    have hx : Tendsto (fun n => 1 + F n + Real.sqrt (G n)) atTop atTop :=
      tendsto_atTop_mono (fun n => by linarith only [Real.sqrt_nonneg (G n)]) hl
    exact (Real.tendsto_sqrt_atTop.comp hx).inv_tendsto_atTop
  let S : Scale := ⟨fun n => zoom (F n) (G n),fun n => zoom_positive (hf n) _,h1⟩
  refine ⟨S,?_,fun n => zoom_low (hf n) _,fun n => zoom_high (hf n) (hg n),
    (hl.eventually (eventually_ge_atTop 1)).mono fun n hn => zoom_lower hn (hg n)⟩
  have h2 : Tendsto (fun n => (S n / Y n)^2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => sq_nonneg _) ?_ hy.inv_tendsto_atTop
    filter_upwards [hy.eventually (eventually_gt_atTop 0)] with n hn
    change (S n / Y n)^2 ≤ (Y n ^ 2 * F n)⁻¹
    rw [← one_div,le_div_iff₀ hn,div_pow,← mul_assoc,
      div_mul_cancel₀ _ (left_ne_zero_of_mul hn.ne')]
    exact zoom_low (hf n) _
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,Real.norm_eq_abs,Real.sqrt_zero] using h2.sqrt

end Higher

end JSPPenrose.AMOuter.Curvature
