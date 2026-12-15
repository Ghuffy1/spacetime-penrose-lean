import JSPPenrose.BrayHalfShellBalance

/-! Selection of a cheap truncation annulus whose distance from the outer scale is controlled. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}
variable {X Y C t h ρ : ℝ}


theorem min_price (hC : 0 < C) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hd : ∀ R > (0:ℝ), ∃ m,
      price R f g m ≤ C * pairEnergy (buffer R) f g + low R g 0 / 4)
    (n : ℕ) (hR : 0 < R) (hh : h ≤ R / 16^(n+1)) :
    ∃ r m, R/16^n ≤ r ∧ r ≤ R ∧ ((n:ℝ)+1) * price r f g m ≤ balance C h R f g := by
  induction n generalizing R with
  | zero =>
    obtain ⟨m,hm⟩ := hd R hR
    have hs : h ≤ R/8 := by norm_num at hh; linarith
    have he := balance_drop hC hR hs hf hg hm
    refine ⟨R,m,by simp,le_rfl,?_⟩
    simp only [Nat.cast_zero,zero_add,one_mul]
    linarith [balance_nn hC h (R/16) f g]
  | succ n ih =>
    obtain ⟨m,hm⟩ := hd R hR
    have hpow : R / 16^(n+1) ≤ R := div_le_self hR.le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16))
    have hs : h ≤ R/8 := by
      rw [pow_succ,div_mul_eq_div_div] at hh
      linarith
    have he := balance_drop hC hR hs hf hg hm
    have hnext : h ≤ (R/16) / 16^(n+1) := by
      rw [← div_mul_eq_div_div,mul_comm (16:ℝ),← pow_succ]
      exact hh
    obtain ⟨s,a,hsl,hsu,he'⟩ := ih (by positivity) hnext
    by_cases hmin : price R f g m ≤ price s f g a
    · refine ⟨R,m,hpow,le_rfl,?_⟩
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ (n:ℝ)+1)]
    · refine ⟨s,a,?_,by linarith,?_⟩
      · rw [pow_succ,mul_comm ((16:ℝ)^n),div_mul_eq_div_div]
        exact hsl
      rw [Nat.cast_succ]
      linarith

theorem cheap (ht : 0 < t) :
    ∃ ρ ∈ Ioc (0:ℝ) (1/16), ∀ R > (0:ℝ), ∀ f g : SpatialPoint → ℝ,
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∃ r m, R*ρ ≤ r/16 ∧ r ≤ R ∧
        price r f g m ≤ t * store (R*ρ) R f g := by
  obtain ⟨C,hC,h⟩ := decay
  obtain ⟨n,hn⟩ := exists_nat_gt ((4*C+1)/t)
  have hn' := (div_lt_iff₀ ht).mp hn
  have hp : (1:ℝ) ≤ 16^n := one_le_pow₀ (by norm_num)
  refine ⟨1/16^(n+1),⟨by positivity,?_⟩,fun R hR f g hf hg => ?_⟩
  · rw [pow_succ]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hh : R*(1/16^(n+1)) ≤ R/16^(n+1) := by rw [mul_one_div]
  obtain ⟨r,m,hr,hr',hm⟩ := min_price hC hf hg (fun R hR => h R hR f g hf hg) n hR hh
  refine ⟨r,m,?_,hr',?_⟩
  · rw [mul_one_div,pow_succ,div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hr (by norm_num)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ)+1)).mp
  refine hm.trans ((balance_le hC hR hf hg).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (store_nn _ _ _ _)

end JSPPenrose.BrayHalf.Shell
