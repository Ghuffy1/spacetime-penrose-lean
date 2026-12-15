import JSPPenrose.ExteriorCovariant

/-! Scalar identities for the flux coefficient and the regularized tangential projection after rescaling the first covector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

theorem scaled_flux_factor {a l q : ℝ} (ha : 0 < a) (hl : 0 < l) (hq : 0 ≤ q) :
    l / Real.sqrt (1+l^2*q) =
      a * (Real.sqrt (a^2*q + (a/l)^2))⁻¹ := by
  have he : a^2*q + (a/l)^2 = (a/l)^2*(1+l^2*q) := by
    field_simp
    ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_nonneg ha.le hl.le)]
  have h := Real.sqrt_pos.mpr (show 0 < 1+l^2*q by positivity)
  field_simp

theorem adjust_correction {l p q : ℝ} (hl : 0 < l) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p+4) / (4+p*(1-(1+l^2*q)⁻¹)) * (l / Real.sqrt (1+l^2*q))^2 =
      (q + (1/l)^2 * (4/(p+4)))⁻¹ := by
  have hd : 0 < 1+l^2*q := by positivity
  have hp' : 0 < p + 4 := by positivity
  have hd' : 0 < 4+p*(1-(1+l^2*q)⁻¹) := by
    have h : 0 ≤ 1-(1+l^2*q)⁻¹ := sub_nonneg.mpr ((inv_le_one₀ hd).mpr
      (le_add_of_nonneg_right (by positivity)))
    positivity
  have hk : 0 < q + (1/l)^2 * (4/(p+4)) := by positivity
  rw [div_pow,Real.sq_sqrt hd.le]
  have he : (4+p*(1-(1+l^2*q)⁻¹)) * (1+l^2*q) = 4+(p+4)*(l^2*q) := by
    field_simp
    ring
  rw [div_mul_div_comm,he]
  field_simp
  ring

theorem scaled_correction {a l p q : ℝ} (ha : 0 < a) (hl : 0 < l) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p+4) / (4+p*(1-(1+l^2*q)⁻¹)) * (l / Real.sqrt (1+l^2*q))^2 =
      (a^2*q + (a/l)^2 * (4/(p+4)))⁻¹ * a^2 := by
  rw [adjust_correction hl hp hq]
  have he : a^2*q + (a/l)^2 * (4/(p+4)) =
      a^2*(q + (1/l)^2*(4/(p+4))) := by
    rw [div_pow,div_pow,one_pow]
    ring
  rw [he,_root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha.ne'),mul_one]

theorem scaled_error {a l p : ℝ} (hp : 0 ≤ p) :
    (a/l)^2 * (4/(p+4)) ∈ Icc (0:ℝ) ((a/l)^2) :=
  ⟨by positivity,mul_le_of_le_one_right (sq_nonneg _)
    ((div_le_one (by positivity : 0 < p+4)).mpr (by linarith only [hp]))⟩

end JSPPenrose.FixedProfileJet.Exterior
