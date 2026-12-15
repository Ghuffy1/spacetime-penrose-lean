import JSPPenrose.WeakGradientEnergyStep

/-! Iterate the energy contraction to all smaller radii and keep the power
strictly above two, as needed for the signed Poisson corrector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

theorem energy_growth_from_steps {R s B D : ℝ}
    (hr : 0 < R) (hr1 : R ≤ 1) (hs : 0 < s) (hs1 : s < 1)
    (hb : 0 ≤ B) (hd : 0 ≤ D) :
    ∃ L > (0:ℝ), ∀ E : ℝ → ℝ, E R ≤ B → MonotoneOn E (Ioc 0 R) →
    (∀ r ∈ Ioc (0:ℝ) R, E (r*s) ≤ s^(5/2:ℝ)/2 * E r + D*r^3) →
    ∀ r ∈ Ioc (0:ℝ) R, E r ≤ L * r^(5/2:ℝ) := by
  let a : ℝ := 5/2
  have ha : 0 < a := by norm_num [a]
  let L := 1 + B/R^a + 2*D/s^a
  have hL : 0 < L := by dsimp only [L]; positivity
  have base : B ≤ L * R^a := by
    rw [← div_le_iff₀ (by positivity : 0 < R^a)]
    dsimp only [L]
    linarith only [show 0 ≤ 2*D/s^a by positivity]
  have load : 2*D ≤ L*s^a := by
    rw [← div_le_iff₀ (by positivity : 0 < s^a)]
    dsimp only [L]
    linarith only [show 0 ≤ B/R^a by positivity]
  refine ⟨L/s^a,by positivity,?_⟩
  intro E init mono step
  let t := fun k : ℕ => R*s^k
  have tr (k : ℕ) : t k ∈ Ioc (0:ℝ) R :=
    ⟨by dsimp only [t]; positivity,mul_le_of_le_one_right hr.le (pow_le_one₀ hs.le hs1.le)⟩
  have next (k : ℕ) : t (k+1) = t k * s := by dsimp only [t]; rw [pow_succ,mul_assoc]
  have iter (k : ℕ) : E (t k) ≤ L * (t k)^a := by
    induction k with
    | zero => simpa only [t,pow_zero,mul_one] using init.trans base
    | succ k ih =>
      rw [next,Real.mul_rpow (tr k).1.le hs.le]
      have pow : (t k)^3 ≤ (t k)^a := by
        have h := Real.rpow_le_rpow_of_exponent_ge (tr k).1 ((tr k).2.trans hr1)
          (by norm_num [a] : a ≤ (3:ℝ))
        norm_num at h
        exact h
      refine (step _ (tr k)).trans ?_
      have one := mul_le_mul_of_nonneg_left ih (show 0 ≤ s^a/2 by positivity)
      have two := mul_le_mul_of_nonneg_left pow hd
      have three := mul_le_mul_of_nonneg_right load (Real.rpow_nonneg (tr k).1.le a)
      change s^a/2 * E (t k) + D*(t k)^3 ≤ _
      linarith only [one,two,three]
  intro r h
  obtain ⟨k,low,up⟩ := exists_nat_pow_near_of_lt_one (div_pos h.1 hr)
    ((div_le_one₀ hr).mpr h.2) hs hs1
  have high : r ≤ t k := by
    simpa only [t,mul_comm] using (div_le_iff₀ hr).mp up
  have lo : t k * s ≤ r := by
    rw [← next]
    simpa only [t,mul_comm] using ((lt_div_iff₀ hr).mp low).le
  have shift := Real.rpow_le_rpow (mul_nonneg (tr k).1.le hs.le) lo ha.le
  rw [Real.mul_rpow (tr k).1.le hs.le] at shift
  refine ((mono h (tr k) high).trans (iter k)).trans ?_
  change L * t k ^ a ≤ L / s^a * r^a
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < s^a), mul_assoc]
  exact mul_le_mul_of_nonneg_left shift hL.le

end JSPPenrose.CompactFlatHessian
