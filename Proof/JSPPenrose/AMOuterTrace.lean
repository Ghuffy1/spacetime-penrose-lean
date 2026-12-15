import JSPPenrose.AMOuterPairings

/-! Orthonormal traces, rank-one matrices, and a weighted trace bound. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

def eye : V₂ := fun i j => if i = j then 1 else 0
def tr (M : V₂) : ℝ := d₂ M eye
def ot (x y : V₁) : V₂ := fun i => x i • y
def mv (M : V₂) (x : V₁) : V₁ := fun i => d₁ (M i) x

def Sym (M : V₂) : Prop := ∀ i j, M i j = M j i

theorem tr_exp (M : V₂) : tr M = ∑ i, M i i := by simp [tr,d₂,d₁,eye]

theorem eye_eye : d₂ eye eye = 3 := by
  change tr eye = 3
  simp [tr_exp,eye,I]

theorem tr_ot (x y : V₁) : tr (ot x y) = d₁ x y := by simp [tr_exp,d₁,ot]

theorem d₂_ot (M : V₂) (x y : V₁) : d₂ M (ot x y) = d₁ x (mv M y) := by
  simp only [d₂,ot,d₁_smul_right]
  rfl

theorem ot_ot (x y z t : V₁) : d₂ (ot x y) (ot z t) = d₁ x z * d₁ y t := by
  simp only [d₂,ot,d₁_smul_left,d₁_smul_right]
  unfold d₁
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem mv_eye (x : V₁) : mv eye x = x := by ext; simp [mv,d₁,eye]

theorem mv_ot (x y z : V₁) : mv (ot x y) z = d₁ y z • x := by
  ext i
  simp only [mv,ot,Pi.smul_apply,smul_eq_mul,d₁_smul_left]
  exact mul_comm _ _

theorem mv_sub (M N : V₂) (x : V₁) : mv (M - N) x = mv M x - mv N x := by
  ext i
  simp only [mv,Pi.sub_apply,d₁_sub_left]

theorem mv_smul (r : ℝ) (M : V₂) (x : V₁) : mv (r • M) x = r • mv M x := by
  ext i
  simp only [mv,Pi.smul_apply,d₁_smul_left,smul_eq_mul]

theorem Sym.mv {M : V₂} (h : Sym M) (x y : V₁) :
    d₁ x (mv M y) = d₁ (mv M x) y := by
  simp only [Curvature.mv,d₁,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h i j]; ring

theorem d₂_trace (M : V₂) : tr M ^ 2 ≤ 3 * d₂ M M := by
  have h := d₂_cs M eye
  rw [eye_eye] at h
  unfold tr
  linarith

/-- Gain in the trace estimate when a graph has vertical tangent. -/
theorem weighted_trace (M : V₂) {v : V₁} {a : ℝ} (hv : d₁ v v = 1) (ha : 0 ≤ a) :
    (1 + a) / (3 + 2 * a) * tr M ^ 2 ≤ d₂ M M + a * d₁ (mv M v) (mv M v) := by
  have hy (t : ℝ) := d₁_nonneg (mv M v - t • v)
  have hm : d₂ (ot v v) eye = 1 := (tr_ot v v).trans hv
  have hz (r t : ℝ) := d₂_nonneg (M - r • eye + t • ot v v)
  let z := tr M / (3 + 2 * a)
  have h := add_nonneg (hz ((1 + a) * z) (a * z)) (mul_nonneg ha (hy z))
  simp only [d₂_add_left,d₂_add_right,d₂_sub_left,d₂_sub_right,d₂_smul_left,d₂_smul_right,
    d₁_sub_left,d₁_sub_right,d₁_smul_left,d₁_smul_right,ot_ot,d₂_comm eye M,
    d₂_comm eye (ot v v),d₂_comm (ot v v) M,hm,eye_eye,d₂_ot M,d₁_comm (mv M v) v,hv] at h
  unfold z tr at h
  unfold tr
  have hp : 0 < 3 + 2 * a := by positivity
  field_simp at h ⊢
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith

end JSPPenrose.AMOuter.Curvature
