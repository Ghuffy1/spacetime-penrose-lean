module

public import HessianPotential

@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open MeasureTheory Metric Set

/-- A common decay rate along the small-slope and affine alternatives at
geometric radii gives an affine approximation at every intermediate radius.
On a small-slope ball the affine comparison is the constant central value. -/
theorem affine_values_from_discrete_alternatives
    (f : SpatialPoint → ℝ) (center : SpatialPoint) (R ratio α L : ℝ)
    (hR : 0 < R) (hρ : 0 < ratio) (hρ1 : ratio < 1) (hα : 0 ≤ α) (hL : 0 ≤ L)
    (hf : ∀ x ∈ closedBall center (2*R), DifferentiableAt ℝ f x)
    (hstep : ∀ n : ℕ, let s := 2 * R * ratio^n
      (∀ x ∈ closedBall center s, ‖fderiv ℝ f x‖ ≤ L*s^α) ∨
      ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ b : ℝ,
        ∀ x ∈ closedBall center s, |f x-(p x+b)| ≤ L*s^(1+α)) :
    ∀ r, 0 < r → r ≤ R → ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ b : ℝ,
      ∀ x ∈ closedBall center (2*r),
        |f x-(p x+b)| ≤ (L/ratio^(1+α))*(2*r)^(1+α) := by
  intro r hr hrR
  obtain ⟨n,hn,hN⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hR)
    ((div_le_one hR).mpr hrR) hρ hρ1
  let s := 2*R*ratio^n
  have hs : 0 < s := by dsimp [s]; positivity
  have hsR : s ≤ 2*R := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hρ.le hρ1.le)
  have hlow : 2*r ≤ s := by
    have h := (div_le_iff₀ hR).mp hN
    dsimp only [s]
    linarith
  have hu : s ≤ (2*r)/ratio := by
    apply (le_div_iff₀ hρ).mpr
    have h := (lt_div_iff₀ hR).mp hn
    rw [pow_succ] at h
    dsimp only [s]
    linarith
  have hdisc : ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ b : ℝ,
      ∀ x ∈ closedBall center s, |f x-(p x+b)| ≤ L*s^(1+α) := by
    rcases hstep n with hdrop | hflat
    · refine ⟨0,f center,?_⟩
      intro x hx
      have hmean := (convex_closedBall center s).norm_image_sub_le_of_norm_fderiv_le
        (fun y hy => hf y (closedBall_subset_closedBall hsR hy)) hdrop
        (mem_closedBall_self hs.le) hx
      have hd : ‖x-center‖ ≤ s := by simpa only [dist_eq_norm] using mem_closedBall.mp hx
      have hsprod := mul_le_mul_of_nonneg_left hd (show 0 ≤ L*s^α by positivity)
      calc
        _ = ‖f x-f center‖ := by simp [Real.norm_eq_abs]
        _ ≤ _ := hmean
        _ ≤ _ := hsprod
        _ = L*s^(1+α) := by rw [Real.rpow_add hs,Real.rpow_one]; ring
    · exact hflat
  obtain ⟨p,b,hp⟩ := hdisc
  refine ⟨p,b,?_⟩
  intro x hx
  calc
    _ ≤ _ := hp x (closedBall_subset_closedBall hlow hx)
    _ ≤ L*((2*r)/ratio)^(1+α) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs.le hu (by positivity)) hL
    _ = _ := by rw [Real.div_rpow (by positivity) hρ.le]; ring

end JSPPenrose.FixedAxisFreezing

