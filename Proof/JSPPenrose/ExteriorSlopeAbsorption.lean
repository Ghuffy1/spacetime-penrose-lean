import JSPPenrose.ExteriorSlopeSystem

/-! Absorbing the quadratic growth on a scale chosen using the size at the selected point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {A : TensorField} {p : SpatialPoint} {R b F : ℝ} {u : SpatialPoint → ℝ}

def threshold (K : ℝ) := 1 / (100000*K)

def estimate (K M t : ℝ) := 8040*M + 16080*K*t^2

theorem threshold_pos {K : ℝ} (hK : 0 < K) : 0 < threshold K := by
  unfold threshold
  positivity

theorem scaled_small {K u : ℝ} (hK : 0 < K) (hu : u ≤ threshold K) :
    100000*K*u ≤ 1 := by
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < 100000*K)).mp hu

theorem absorb_slope {K M t w v : ℝ}
    (hK : 0 < K) (hv : 0 ≤ v) (hs : v ≤ threshold K)
    (hw : 0 ≤ w) (ht : w ≤ t)
    (hb : v ≤ 4020*(M + K*(w+2*v)^2)) :
    v ≤ estimate K M t := by
  have h₁ := mul_le_mul_of_nonneg_right (scaled_small hK hs) hv
  have h₂ := mul_nonneg hK.le (sq_nonneg (w-2*v))
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw ht 2) hK.le
  unfold estimate
  linarith only [hv,h₁,h₂,h₃,hb,mul_nonneg hK.le (sq_nonneg v)]

theorem absorb_radius {K M r d H : ℝ} (hK : 0 < K) (hd : 0 < d) (hH : 0 < H)
    (hb : 0 ≤ b) (hdr : d ≤ r) (hs : r*b ≤ threshold K)
    (he : estimate K M (r*b) < threshold K)
    (h : ∀ R : ℝ, 0 < R → R ≤ d → 3000*R*(K*(b+2*H)) ≤ 1 →
      R*H ≤ 4020*(M + K*(R*(b+2*H))^2)) :
    d*H ≤ estimate K M (r*b) := by
  let R := min d (threshold K/H)
  have hr : 0 < R := lt_min hd (div_pos (threshold_pos hK) hH)
  have hl : R ≤ d := min_le_left _ _
  have hu : R*H ≤ threshold K := (le_div_iff₀ hH).mp (min_le_right _ _)
  have h₁ := mul_le_mul_of_nonneg_right (hl.trans hdr) hb
  have h₂ : 3000*R*(K*(b+2*H)) ≤ 1 := by
    linarith only [scaled_small hK (h₁.trans hs),scaled_small hK hu]
  have h₃ := h R hr hl h₂
  rw [show R*(b+2*H) = R*b+2*(R*H) by ring] at h₃
  have h₄ := absorb_slope hK (mul_nonneg hr.le hH.le) hu (mul_nonneg hr.le hb) h₁ h₃
  have eq : R = d := (min_lt_iff.mp
    (show min d (threshold K/H) < threshold K/H from
      (lt_div_iff₀ hH).mpr (h₄.trans_lt he))).elim (fun l => min_eq_left l.le)
      (fun l => (lt_irrefl _ l).elim)
  rwa [eq] at h₄

end JSPPenrose.FixedProfileJet.Exterior
