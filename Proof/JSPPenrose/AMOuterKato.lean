import JSPPenrose.AMOuterProjection
import JSPPenrose.AMOuterRicci

/-! Projected Kato bound for the Bochner and Simons gradient coupling. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

def proj (y : V₁) (A : V₂) : V₃ :=
  symProd y A - (2 / 5 : ℝ) • symProd (mv A y) eye

theorem d₃_proj {T : V₃} (ht : Sym₃ T) (h0 : ∀ i, tr (T i) = 0) (y : V₁) (A : V₂) :
    d₃ T (proj y A) = d₁ y (contract T A) := by
  have he : contract T eye = 0 := funext h0
  rw [proj,d₃_sub_right,d₃_smul_right,d₃_symProd ht,d₃_symProd ht,he]
  simp [d₁]

theorem proj_sq (y : V₁) {A : V₂} (ha : Sym A) (ht : tr A = 0) :
    d₃ (proj y A) (proj y A) ≤ 3 / 5 * d₂ A A * d₁ y y := by
  have hE : Sym eye := by intro i j; simp [eye,eq_comm]
  have h1 : d₂ A eye = 0 := ht
  simp only [proj,d₃_sub_left,d₃_sub_right,d₃_smul_left,d₃_smul_right,
    symProd_pair ha ha,symProd_pair ha hE,symProd_pair hE ha,symProd_pair hE hE,
    d₂_comm eye A,h1,eye_eye,mv_eye,ha.mv y (mv A y),d₁_comm (mv A (mv A y)) y]
  linarith only [ricci ha ht y]

theorem kato {T : V₃} (ht : Sym₃ T) (h0 : ∀ i, tr (T i) = 0)
    {A : V₂} (ha : Sym A) (htr : tr A = 0) (y : V₁) (r : ℝ) :
    -(7 / 5) * r^2 * d₂ A A * d₁ y y ≤
      3 / 7 * d₃ T T - 2 * r * d₁ y (contract T A) := by
  have h := d₃_nonneg (T - (7 / 3 * r) • proj y A)
  simp only [d₃_sub_left,d₃_sub_right,d₃_smul_left,d₃_smul_right,
    d₃_comm (proj y A) T,d₃_proj ht h0] at h
  linarith only [h,mul_le_mul_of_nonneg_left (proj_sq y ha htr) (sq_nonneg r)]

end JSPPenrose.AMOuter.Curvature
