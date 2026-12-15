import JSPPenrose.AMOuterPlane

/-! The rotation from a Euclidean coordinate graph to its tangent-normal frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

def rotation (n : V₁) (a : ℝ) : V₂ := fun i => eye i - (n i / (1+a)) • n

theorem d₁_eye (i : I) (x : V₁) : d₁ (eye i) x = x i := by simp [d₁,eye]

theorem rotation_sym (n : V₁) (a : ℝ) : Sym (rotation n a) := by
  intro i j
  simp only [rotation,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,eye]
  by_cases hij : i = j
  · subst j; rfl
  · simp [hij,Ne.symm hij]; ring

theorem rotation_perp {n : V₁} {a : ℝ} (ha : 0 < a) (hn : d₁ n n + a^2 = 1) (i : I) :
    d₁ (rotation n a i) n = n i * a := by
  unfold rotation
  rw [d₁_sub_left,d₁_eye,d₁_smul_left]
  field_simp
  linear_combination -(n i) * hn

theorem rotation_basis {n : V₁} {a : ℝ} (ha : 0 < a) (hn : d₁ n n + a^2 = 1) (i j : I) :
    d₁ (rotation n a i) (rotation n a j) = eye i j - n i * n j := by
  change d₁ (eye i - (n i / (1+a)) • n) (rotation n a j) = _
  rw [d₁_sub_left,d₁_eye,d₁_smul_left,d₁_comm n,rotation_perp ha hn,rotation_sym n a j i]
  simp only [rotation,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp; ring

def adapted (n : V₁) (a : ℝ) (ha : 0 < a) (hn : d₁ n n + a^2 = 1) : Plane where
  U := rotation n a
  v := 0 - n
  n := n
  a := a
  basis i j := by rw [rotation_basis ha hn]; simp
  perp i := by rw [rotation_perp ha hn]; simp
  unit := hn
  dual i j := by
    rw [← rotation_basis ha hn]
    exact Finset.sum_congr rfl fun k _ => by rw [rotation_sym n a i k,rotation_sym n a j k]
  mix k := by
    have ht := rotation_perp ha hn k
    unfold d₁ at ht
    simp only [Pi.sub_apply,Pi.zero_apply,zero_sub,neg_mul,Finset.sum_neg_distrib]
    rw [← neg_inj,neg_neg,neg_neg,mul_comm a,← ht]
    exact Finset.sum_congr rfl fun i _ => by rw [rotation_sym n a i k,mul_comm]
  vert := by
    simp only [d₁_sub_left,d₁_sub_right]
    have he (x : V₁) : d₁ 0 x = 0 := by simp [d₁]
    rw [he,he,d₁_comm n 0,he]
    linarith

def cosine (p : V₁) : ℝ := (Real.sqrt (1 + d₁ p p))⁻¹
theorem cosine_pos (p : V₁) : 0 < cosine p := by
  have h := d₁_nonneg p
  unfold cosine; positivity

theorem cosine_identity (p : V₁) : (1 + d₁ p p) * cosine p ^ 2 = 1 := by
  have h := d₁_nonneg p
  unfold cosine
  rw [inv_pow,Real.sq_sqrt (by positivity)]
  exact mul_inv_cancel₀ (by positivity)

theorem slope_normal_unit (p : V₁) :
    d₁ (cosine p • p) (cosine p • p) + cosine p^2 = 1 := by
  rw [d₁_smul_left,d₁_smul_right]
  linarith only [cosine_identity p]

def graphPlane (p : V₁) : Plane :=
  adapted (cosine p • p) (cosine p) (cosine_pos p) (slope_normal_unit p)

end JSPPenrose.AMOuter.Curvature
