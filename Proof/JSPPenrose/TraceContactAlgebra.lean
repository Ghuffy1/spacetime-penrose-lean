import JSPPenrose.TraceScaledFactors

/-! The factor multiplying the reparametrization error is controlled by the ratio of capillarity to lapse. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

theorem reparametrized_inequality {s τ a l w h d F M X Q : ℝ}
    (hs : s^2 = 1) (hw : 0 ≤ w) (hq : 0 ≤ Q)
    (hq' : τ^2 * Q ≤ (τ/l)^2)
    (he : M + a*w*F = τ*h)
    (hc : X ≤ a*s*F + d*((s*τ)^2*Q)) :
    s*M + w*X ≤ s*τ*h + w * (|d| * (τ/l)^2) := by
  rw [mul_pow,hs,one_mul] at hc
  have h₁ := mul_le_mul_of_nonneg_left hc hw
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul (le_abs_self d) hq' (mul_nonneg (sq_nonneg _) hq) (abs_nonneg d)) hw
  linarith only [h₁,h₂,congrArg (s * ·) he]

theorem sign_square {s : ℝ} (hs : |s| = 1) : s^2 = 1 := by
  rw [← sq_abs,hs,one_pow]

end JSPPenrose.FixedProfileJet.Exterior
