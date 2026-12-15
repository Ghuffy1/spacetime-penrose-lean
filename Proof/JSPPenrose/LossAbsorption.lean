import JSPPenrose.DeformationSourceIdentity

/-! An algebraic estimate for the negative source, retaining three quarters of the positive capillarity term. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

theorem young_loss {d a b p q : ℝ} (hd : 0 < d) :
    a * b * (p+q) ≤ d/4 * b^2 + 2 * a^2/d * (p^2 + q^2) := by
  apply le_of_mul_le_mul_left _ hd
  field_simp
  nlinarith only [sq_nonneg (d*b-2*a*(p+q)),sq_nonneg (a*(p-q))]

theorem weight_bounds {w b : ℝ} (hw : 0 < w) (hb : 0 ≤ b) (eq : w^2 = 1+b^2) :
    w ≤ 1+b ∧ w * (1-(w^2)⁻¹) ≤ b := by
  have a : b ≤ w := le_of_sq_le_sq (by linarith only [eq]) hw.le
  refine ⟨le_of_sq_le_sq (by nlinarith only [eq,hb]) (by positivity),?_⟩
  have h := mul_le_mul_of_nonneg_right a hb
  apply le_of_mul_le_mul_left _ hw
  rw [← mul_assoc,← pow_two,mul_sub,mul_one,mul_inv_cancel₀ (by positivity)]
  linarith only [eq,h]

theorem absorb_band {u L l w q δ τ C p₀ p₁ E a : ℝ}
    (hL : 0 ≤ L) (hL' : L ≤ E) (hl : 0 < l) (hl' : l ≤ E)
    (hw : 0 < w) (hq : 0 ≤ q) (hδ : 0 < δ) (hτ : 0 < τ)
    (hC : 0 ≤ C) (h₀ : 0 ≤ p₀) (h₁ : 0 ≤ p₁) (ha : a ≤ 1)
    (eq : w^2 = 1 + l^2*q) (hu : u = L*w) :
    u * (a * C * (p₀ + (1-(w^2)⁻¹)*p₁)) ≤
      δ/4 * (L * τ * l * q) + E*C*p₀ + 2*(E*C)^2/(δ*τ) * (p₀^2+p₁^2) := by
  let b := l * Real.sqrt q
  have hb : 0 ≤ b := by unfold b; positivity
  have b2 : b^2 = l^2*q := by unfold b; rw [mul_pow,Real.sq_sqrt hq]
  obtain ⟨wb,vb⟩ := weight_bounds hw hb (eq.trans (congrArg (1+·) b2.symm))
  have v : 0 ≤ 1-(w^2)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by rw [eq]; exact le_add_of_nonneg_right (by positivity)))
  have first : w * (p₀ + (1-(w^2)⁻¹)*p₁) ≤ p₀ + b*(p₀+p₁) := by
    rw [mul_add w,← mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right wb h₀,mul_le_mul_of_nonneg_right vb h₁]
  have y : C*b*(p₀+p₁) ≤ δ*τ/l/4*b^2 + 2*(C : ℝ)^2/(δ*τ/l)*(p₀^2+p₁^2) :=
    young_loss (by positivity)
  have hE : 0 ≤ E := hL.trans hL'
  have ke : L*l ≤ E^2 := by rw [pow_two]; gcongr
  have v₁ : L * (2*(C : ℝ)^2/(δ*τ/l)) ≤ 2*(E*C)^2/(δ*τ) := by
    rw [div_div_eq_mul_div,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right ke (sq_nonneg C)]
  calc
    _ ≤ u * (1 * C * (p₀ + (1-(w^2)⁻¹)*p₁)) := by
      rw [hu]
      gcongr
    _ = L*C * (w * (p₀ + (1-(w^2)⁻¹)*p₁)) := by rw [hu]; ring
    _ ≤ L*C * (p₀ + b*(p₀+p₁)) := mul_le_mul_of_nonneg_left first (by positivity)
    _ = L*C*p₀ + L*(C*b*(p₀+p₁)) := by ring
    _ ≤ E*C*p₀ + L*(δ*τ/l/4*b^2 + 2*(C : ℝ)^2/(δ*τ/l)*(p₀^2+p₁^2)) :=
      add_le_add (by gcongr) (mul_le_mul_of_nonneg_left y hL)
    _ = δ/4*(L*τ*l*q) + E*C*p₀ + L*(2*(C : ℝ)^2/(δ*τ/l))*(p₀^2+p₁^2) := by
      rw [b2]
      field_simp
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right v₁ (by positivity))

end JSPPenrose.Deformation
