import JSPPenrose.AMOuterTrace

/-! Sharp Ricci inequalities in dimensions two and three. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

theorem ricci_aux {A P : V₂} {y : V₁} {c : ℝ} (hs : Sym A) (hP : Sym P)
    (ht : d₂ A P = 0) (hp : mv P (mv A y) = mv A y)
    (hc : c * d₂ P P = 2) (hu : c ≤ 1) :
    d₁ (mv A y) (mv A y) ≤ (1 - c / 2) * d₂ A A * d₁ y y := by
  let x := mv A y
  let R := ot x y + ot y x - (c * d₁ x y) • P
  have ha : d₂ A R = 2 * d₁ x x := by
    simp only [R,d₂_sub_right,d₂_add_right,d₂_smul_right,ht,d₂_ot,hs.mv y x]
    change d₁ x x + d₁ x x - _ * 0 = _
    ring
  have h1 : d₂ P (ot y x) = d₁ x y := by rw [d₂_ot,hp,d₁_comm]
  have h2 : d₂ P (ot x y) = d₁ x y := by rw [d₂_ot,hP.mv x y,hp]
  have hr : d₂ R R ≤ (4 - 2 * c) * d₁ x x * d₁ y y := by
    simp only [R,d₂_sub_left,d₂_sub_right,d₂_add_left,d₂_add_right,
      d₂_smul_left,d₂_smul_right,d₂_comm (ot x y) P,d₂_comm (ot y x) P,
      h1,h2,ot_ot,d₁_comm y x]
    have he := mul_le_mul_of_nonneg_left (d₁_cs x y) (sub_nonneg.mpr hu)
    linear_combination 2 * he + (c * d₁ x y ^ 2) * hc
  rcases (d₁_nonneg x).eq_or_lt with hx | hx
  · change d₁ x x ≤ _
    rw [← hx]
    exact mul_nonneg (mul_nonneg (by linarith) (d₂_nonneg A)) (d₁_nonneg y)
  · have h := (d₂_cs A R).trans (mul_le_mul_of_nonneg_left hr (d₂_nonneg A))
    rw [ha] at h
    apply (mul_le_mul_iff_left₀ hx).mp
    change d₁ x x * d₁ x x ≤ _
    linarith

theorem ricci {A : V₂} (hs : Sym A) (ht : tr A = 0) (y : V₁) :
    d₁ (mv A y) (mv A y) ≤ 2 / 3 * d₂ A A * d₁ y y := by
  have he : Sym eye := by intro i j; simp [eye,eq_comm]
  have h := ricci_aux (P:=eye) (c:=2/3) (y:=y) hs he ht
    (mv_eye _) (by rw [eye_eye]; norm_num) (by norm_num)
  linarith

theorem ricci_cylinder {A : V₂} {v : V₁} (hs : Sym A) (ht : tr A = 0)
    (hv : d₁ v v = 1) (ha : mv A v = 0) (y : V₁) :
    d₁ (mv A y) (mv A y) ≤ 1 / 2 * d₂ A A * d₁ y y := by
  let P := eye - ot v v
  have he : Sym P := by intro i j; simp [P,eye,eq_comm,ot,mul_comm]
  have hz : d₁ v (mv A y) = 0 := by rw [hs.mv v y,ha]; simp [d₁]
  have hp : mv P (mv A y) = mv A y := by
    rw [mv_sub,mv_eye,mv_ot,hz,zero_smul,sub_zero]
  have ht' : d₂ A P = 0 := by
    unfold P
    rw [d₂_sub_right,d₂_ot,ha,show d₂ A eye = 0 from ht]
    simp [d₁]
  have hc : 1 * d₂ P P = 2 := by
    have heq : d₂ (ot v v) eye = 1 := (tr_ot v v).trans hv
    simp only [P,d₂_sub_left,d₂_sub_right,d₂_comm eye (ot v v),eye_eye,ot_ot,hv,heq]
    norm_num
  have h := ricci_aux (c:=1) hs he ht' hp hc (le_refl _)
  linarith

end JSPPenrose.AMOuter.Curvature
