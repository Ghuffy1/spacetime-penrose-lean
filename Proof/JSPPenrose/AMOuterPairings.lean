import JSPPenrose.AMOuterCoefficients
import Mathlib.Algebra.BigOperators.Fin

/-! Contractions of tensors in an orthonormal three-frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

abbrev I := Fin 3
abbrev V₁ := I → ℝ
abbrev V₂ := I → V₁
abbrev V₃ := I → V₂

def d₁ (x y : V₁) : ℝ := ∑ i, x i * y i
def d₂ (x y : V₂) : ℝ := ∑ i, d₁ (x i) (y i)
def d₃ (x y : V₃) : ℝ := ∑ i, d₂ (x i) (y i)

theorem d₁_comm (x y : V₁) : d₁ x y = d₁ y x := by
  unfold d₁
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem d₁_add_left (x y z : V₁) : d₁ (x + y) z = d₁ x z + d₁ y z := by
  simp only [d₁,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem d₁_add_right (x y z : V₁) : d₁ z (x + y) = d₁ z x + d₁ z y := by
  rw [d₁_comm,d₁_add_left,d₁_comm x z,d₁_comm y z]

theorem d₁_sub_left (x y z : V₁) : d₁ (x - y) z = d₁ x z - d₁ y z := by
  simp only [d₁,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem d₁_sub_right (x y z : V₁) : d₁ z (x - y) = d₁ z x - d₁ z y := by
  rw [d₁_comm,d₁_sub_left,d₁_comm x z,d₁_comm y z]

theorem d₁_smul_left (r : ℝ) (x z : V₁) : d₁ (r • x) z = r * d₁ x z := by
  simp only [d₁,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem d₁_smul_right (r : ℝ) (x z : V₁) : d₁ z (r • x) = r * d₁ z x := by
  rw [d₁_comm,d₁_smul_left,d₁_comm x z]

theorem d₁_nonneg (x : V₁) : 0 ≤ d₁ x x := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_self_nonneg _

theorem d₁_cs (x y : V₁) : d₁ x y ^ 2 ≤ d₁ x x * d₁ y y := by
  have h (t : ℝ) := d₁_nonneg (x - t • y)
  simp only [d₁_sub_left,d₁_sub_right,d₁_smul_left,d₁_smul_right,d₁_comm y x] at h
  rcases (d₁_nonneg y).eq_or_lt with hy | hy
  · have hz : d₁ x y = 0 := by
      by_contra ne
      have he := h ((d₁ x x + 1) / (2 * d₁ x y))
      have hid : (d₁ x x + 1) / (2 * d₁ x y) * d₁ x y = (d₁ x x + 1) / 2 := by
        field_simp
      rw [← hy,mul_zero,sub_zero,hid] at he
      linarith
    simp [hz,← hy]
  · have he := h (d₁ x y / d₁ y y)
    field_simp at he
    linarith

theorem d₂_comm (x y : V₂) : d₂ x y = d₂ y x := by
  unfold d₂
  exact Finset.sum_congr rfl fun _ _ => d₁_comm _ _

theorem d₂_add_left (x y z : V₂) : d₂ (x + y) z = d₂ x z + d₂ y z := by
  simp only [d₂,Pi.add_apply,d₁_add_left,Finset.sum_add_distrib]

theorem d₂_add_right (x y z : V₂) : d₂ z (x + y) = d₂ z x + d₂ z y := by
  rw [d₂_comm,d₂_add_left,d₂_comm x z,d₂_comm y z]

theorem d₂_sub_left (x y z : V₂) : d₂ (x - y) z = d₂ x z - d₂ y z := by
  simp only [d₂,Pi.sub_apply,d₁_sub_left,Finset.sum_sub_distrib]

theorem d₂_sub_right (x y z : V₂) : d₂ z (x - y) = d₂ z x - d₂ z y := by
  rw [d₂_comm,d₂_sub_left,d₂_comm x z,d₂_comm y z]

theorem d₂_smul_left (r : ℝ) (x z : V₂) : d₂ (r • x) z = r * d₂ x z := by
  simp only [d₂,Pi.smul_apply,d₁_smul_left,Finset.mul_sum]

theorem d₂_smul_right (r : ℝ) (x z : V₂) : d₂ z (r • x) = r * d₂ z x := by
  rw [d₂_comm,d₂_smul_left,d₂_comm x z]

theorem d₂_nonneg (x : V₂) : 0 ≤ d₂ x x := by
  apply Finset.sum_nonneg
  intro i _
  exact d₁_nonneg _

theorem d₂_cs (x y : V₂) : d₂ x y ^ 2 ≤ d₂ x x * d₂ y y := by
  have h (t : ℝ) := d₂_nonneg (x - t • y)
  simp only [d₂_sub_left,d₂_sub_right,d₂_smul_left,d₂_smul_right,d₂_comm y x] at h
  rcases (d₂_nonneg y).eq_or_lt with hy | hy
  · have hz : d₂ x y = 0 := by
      by_contra ne
      have he := h ((d₂ x x + 1) / (2 * d₂ x y))
      have hid : (d₂ x x + 1) / (2 * d₂ x y) * d₂ x y = (d₂ x x + 1) / 2 := by
        field_simp
      rw [← hy,mul_zero,sub_zero,hid] at he
      linarith
    simp [hz,← hy]
  · have he := h (d₂ x y / d₂ y y)
    field_simp at he
    linarith

theorem d₃_comm (x y : V₃) : d₃ x y = d₃ y x := by
  unfold d₃
  exact Finset.sum_congr rfl fun _ _ => d₂_comm _ _

theorem d₃_add_left (x y z : V₃) : d₃ (x + y) z = d₃ x z + d₃ y z := by
  simp only [d₃,Pi.add_apply,d₂_add_left,Finset.sum_add_distrib]

theorem d₃_add_right (x y z : V₃) : d₃ z (x + y) = d₃ z x + d₃ z y := by
  rw [d₃_comm,d₃_add_left,d₃_comm x z,d₃_comm y z]

theorem d₃_sub_left (x y z : V₃) : d₃ (x - y) z = d₃ x z - d₃ y z := by
  simp only [d₃,Pi.sub_apply,d₂_sub_left,Finset.sum_sub_distrib]

theorem d₃_sub_right (x y z : V₃) : d₃ z (x - y) = d₃ z x - d₃ z y := by
  rw [d₃_comm,d₃_sub_left,d₃_comm x z,d₃_comm y z]

theorem d₃_smul_left (r : ℝ) (x z : V₃) : d₃ (r • x) z = r * d₃ x z := by
  simp only [d₃,Pi.smul_apply,d₂_smul_left,Finset.mul_sum]

theorem d₃_smul_right (r : ℝ) (x z : V₃) : d₃ z (r • x) = r * d₃ z x := by
  rw [d₃_comm,d₃_smul_left,d₃_comm x z]

theorem d₃_nonneg (x : V₃) : 0 ≤ d₃ x x := by
  apply Finset.sum_nonneg
  intro i _
  exact d₂_nonneg _

theorem d₃_cs (x y : V₃) : d₃ x y ^ 2 ≤ d₃ x x * d₃ y y := by
  have h (t : ℝ) := d₃_nonneg (x - t • y)
  simp only [d₃_sub_left,d₃_sub_right,d₃_smul_left,d₃_smul_right,d₃_comm y x] at h
  rcases (d₃_nonneg y).eq_or_lt with hy | hy
  · have hz : d₃ x y = 0 := by
      by_contra ne
      have he := h ((d₃ x x + 1) / (2 * d₃ x y))
      have hid : (d₃ x x + 1) / (2 * d₃ x y) * d₃ x y = (d₃ x x + 1) / 2 := by
        field_simp
      rw [← hy,mul_zero,sub_zero,hid] at he
      linarith
    simp [hz,← hy]
  · have he := h (d₃ x y / d₃ y y)
    field_simp at he
    linarith

end JSPPenrose.AMOuter.Curvature
