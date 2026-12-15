module
public import JSPPenrose.LocalLpEnergy

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
namespace JSPPenrose.LocalLpFreezing
open MeasureTheory Filter Set EllipticPdes.Regularity EllipticPdes.Sobolev
open scoped ENNReal NNReal ContDiff

theorem integrable_compact_power (f : E → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (n : ℕ) (hn : n ≠ 0) : Integrable (fun x => (f x)^n) := by
  have hφ : Continuous (fun t : ℝ => t^n) := continuous_pow n
  exact (hφ.comp hf).integrable_of_hasCompactSupport (hc.comp_left (g:=fun t => t^n) (zero_pow hn))

theorem eighth_of_fourth (φ η : E → ℝ) (hφ : ContDiff ℝ (⊤:ℕ∞) φ)
    (hc : HasCompactSupport φ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hone : ∀ x ∈ tsupport φ, η x = 1) (m : ℝ) (hm : ∀ x ∈ tsupport η, |φ x| ≤ m)
    (j : Fin 3) :
    (∫ x, partialD j φ x ^ 8) ≤ (16*32^7)*m^8*(∫ x, partialD j η x ^ 8) +
      (14*28^3)*m^4*(∫ x, ‖iteratedFDeriv ℝ 2 φ x‖^(4:ℕ)) := by
  have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have h := ZenodoInterpolation.centered_cutoff_interpolation j φ η hφ₂ hη hcη 0 m (by simpa using hm)
  have heq (x : E) : η x * partialD j φ x = partialD j φ x := by
    by_cases hx : x ∈ tsupport φ
    · rw [hone x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (tsupport_partialD_subset j φ ht)),mul_zero]
  have heq2 (x : E) : η x ^ 2 * partialD j (partialD j φ) x = partialD j (partialD j φ) x := by
    by_cases hx : x ∈ tsupport φ
    · rw [hone x hx, one_pow, one_mul]
    · have hz : partialD j (partialD j φ) x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun ht =>
          hx (tsupport_partialD_subset j φ (tsupport_partialD_subset j (partialD j φ) ht)))
      rw [hz,mul_zero]
  simp_rw [heq,heq2] at h
  apply h.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hcH := hc.iteratedFDeriv (𝕜:=ℝ) 2
  have hcontH : Continuous (iteratedFDeriv ℝ 2 φ) := hφ.continuous_iteratedFDeriv (by simp)
  apply integral_mono
  · exact integrable_compact_power _ (contDiff_partialD (contDiff_partialD hφ j) j).continuous
      (hasCompactSupport_partialD (hasCompactSupport_partialD hc j) j) 4 (by norm_num)
  · exact integrable_compact_power _ hcontH.norm hcH.norm 4 (by norm_num)
  · intro x
    simpa [(by decide : Even 4).pow_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (partial_second_abs_le hφ₂ j j x) 4

private theorem fourth_add (a b : ℝ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
  have hs : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith only [sq_nonneg (a-b)]
  nlinarith only [pow_le_pow_left₀ (sq_nonneg _) hs 2, sq_nonneg (a^2-b^2)]

theorem fourth_of_quadratic_source {s b K d₀ d₁ d₂ : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hsource : |s| ≤ b + K*(d₀^2+d₁^2+d₂^2)) :
    s^4 ≤ 64*(b^4 + K^4*(d₀^8+d₁^8+d₂^8)) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hsource 4
  rw [(by decide : Even 4).pow_abs] at h
  have ha := fourth_add (b+K*d₀^2) (K*d₁^2+K*d₂^2)
  nlinarith only [h,ha,fourth_add b (K*d₀^2), fourth_add (K*d₁^2) (K*d₂^2)]

end JSPPenrose.LocalLpFreezing
