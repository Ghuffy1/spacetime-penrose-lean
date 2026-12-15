import JSPPenrose.ExteriorWindowAction

/-! Absorption of the derivative of the cutoff by the radially weighted current square. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open MeasureTheory DeGiorgi

theorem window_algebra {c q D V X A K r k η : ℝ}
    (hk : 0 < k) (hr : 0 < r) (hv : 0 ≤ V) (hq : 0 ≤ q)
    (hη : |η| ≤ 1) (hX : r * X ≤ K)
    (hd : k⁻¹ * (c + (r*V)^2) ≤ D + q)
    (ha : |A| ≤ 6 * |η| * X * V) :
    η^2 * c ≤ k * (A + (η*η)*D) + (k*q + 9*k^2*K^2 * (r^4)⁻¹) := by
  have h₁ : c + (r*V)^2 ≤ k * (D + q) := (inv_mul_le_iff₀ hk).mp hd
  have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg η)
  have hs : η^2 ≤ 1 := by simpa only [sq_abs,one_pow] using
    (pow_le_pow_left₀ (abs_nonneg η) hη 2)
  have h₃ := mul_le_mul_of_nonneg_left hs (mul_nonneg hk.le hq)
  have h₄ : -A ≤ 6 * |η| * (K / r) * V :=
    ((neg_le_abs _).trans ha).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mpr ((mul_comm _ _).le.trans hX))
        (by positivity)) hv)
  have h₅ : k * (6 * |η| * (K/r) * V) ≤ η^2 * (r*V)^2 + 9*k^2*K^2 * (r^4)⁻¹ := by
    have h := sq_nonneg (|η| * (r * V) - 3*k*K/r^2)
    rw [sub_sq,mul_pow,sq_abs] at h
    have eq : 2 * (|η| * (r*V)) * (3*k*K/r^2) = k * (6 * |η| * (K/r) * V) := by
      field_simp
      ring
    rw [eq] at h
    have eq' : (3*k*K/r^2)^2 = 9*k^2*K^2 * (r^4)⁻¹ := by
      field_simp
      ring
    rw [eq'] at h
    linarith only [h]
  linarith only [h₂,h₃,h₅,mul_le_mul_of_nonneg_left h₄ hk.le]

end JSPPenrose.FixedProfileJet.Exterior
