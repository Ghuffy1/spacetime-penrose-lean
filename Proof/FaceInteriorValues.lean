module
public import HalfAffineGradient

/-! Gluing boundary Taylor values to scale-invariant interior affine values. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter Metric Set
open scoped ContDiff Topology

theorem join_face_and_relative_interior_affine_values {α β B D : ℝ}
    (hα : 0<α) (hβ : 0<β) (hB : 0≤B) (hD : 0≤D) :
    ∃ γ > (0:ℝ), γ≤1 ∧ ∃ C ≥ (0:ℝ),
    ∀ (f : SpatialPoint → ℝ) (x z : SpatialPoint) (R : ℝ), 0<R → R≤1 →
    dist x z=x 0 →
    (∃ p : SpatialPoint →L[ℝ] ℝ, ∃ b : ℝ, ∀ y∈closedBall x R, 0≤y 0 →
      |f y-(p y+b)|≤B*‖y-z‖^(1+α)) →
    (0<x 0 → hasAffineValueBounds f x (x 0/2) (D/(x 0/2)^β) β) →
    hasUpperAffineValueBounds f x R C γ := by
  let μ := 1/(1+α/2)
  have hden : 0<1+α/2 := by linarith
  have hμ : 0<μ := one_div_pos.mpr hden
  have hμ1 : μ<1 := (div_lt_one hden).mpr (by linarith)
  have hμα : 1<μ*(1+α) := by
    dsimp only [μ]
    rw [one_div,← div_eq_inv_mul,one_lt_div hden]
    linarith
  let γ := min 1 (min (μ*(1+α)-1) (β*(1-μ)))
  have hγ : 0<γ := lt_min zero_lt_one (lt_min (sub_pos.mpr hμα) (mul_pos hβ (sub_pos.mpr hμ1)))
  have hγ1 : γ≤1 := min_le_left _ _
  have hγa : 1+γ≤μ*(1+α) := by
    have h := (min_le_right 1 _).trans (min_le_left (μ*(1+α)-1) (β*(1-μ)))
    change γ ≤ _ at h
    linarith
  have hγb : γ≤β*(1-μ) := (min_le_right _ _).trans (min_le_right _ _)
  let C := max (B*3^(1+α)) D
  have hC : 0≤C := hD.trans (le_max_right _ _)
  refine ⟨γ,hγ,hγ1,C,hC,?_⟩
  intro f x z R hR hR1 hz hface hins s hs hsR
  have hs1 := hsR.trans hR1
  have hμs : s≤s^μ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hs hs1 hμ1.le
  by_cases hnear : x 0≤2*s^μ
  · obtain ⟨p,b,hpb⟩ := hface
    refine ⟨p,b,fun y hy hy0 => ?_⟩
    have hdist : ‖y-z‖≤3*s^μ := by
      have hh := dist_triangle y x z
      rw [hz,dist_eq_norm y z] at hh
      linarith only [hh,mem_closedBall.mp hy,hμs,hnear]
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hdist (show 0≤1+α by linarith)
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) (Real.rpow_nonneg hs.le _),
      ← Real.rpow_mul hs.le] at hpow
    have hex := Real.rpow_le_rpow_of_exponent_ge hs hs1 hγa
    calc _ ≤ B*‖y-z‖^(1+α) := hpb _ (closedBall_subset_closedBall hsR hy) hy0
         _ ≤ B*((3:ℝ)^(1+α)*s^(1+γ)) := mul_le_mul_of_nonneg_left
           (hpow.trans (mul_le_mul_of_nonneg_left hex (Real.rpow_nonneg (by norm_num) _))) hB
         _ ≤ C*s^(1+γ) := by rw [←mul_assoc]; exact
           mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hs.le _)
  · have hheight : s^μ<x 0/2 := by linarith
    have ht : 0<s^μ := Real.rpow_pos_of_pos hs _
    have hh : 0<x 0 := by linarith
    obtain ⟨p,b,hp⟩ := hins hh s hs (hμs.trans hheight.le)
    refine ⟨p,b,fun y hy _ => (hp y hy).trans ?_⟩
    have hdiv := div_le_div_of_nonneg_left hD (Real.rpow_pos_of_pos ht β)
      (Real.rpow_le_rpow ht.le hheight.le hβ.le)
    have hid : (D/(s^μ)^β)*s^(1+β)=D*s^(1+β*(1-μ)) := by
      rw [← Real.rpow_mul hs.le,div_mul_eq_mul_div,mul_div_assoc,← Real.rpow_sub hs]
      ring_nf
    calc _ ≤ (D/(s^μ)^β)*s^(1+β) := mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hs.le _)
         _ = _ := hid
         _ ≤ C*s^(1+γ) := mul_le_mul (le_max_right _ _)
           (Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith)) (Real.rpow_nonneg hs.le _) hC
end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.join_face_and_relative_interior_affine_values
