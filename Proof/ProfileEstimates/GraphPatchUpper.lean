module

public import ProfileEstimates.GraphMoserIteration

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Filter MeasureTheory Set CoupledWarp ClosedFloorEstimates
open scoped Topology Classical

/-- A cutoff equal to one on the inner patch turns the global sixth-power
gain into a gain of unweighted exponential moments on nested patches. -/
theorem patch_moment_gain_of_cutoff {X : Type*} [MeasurableSpace X] (μ : Measure X) (U V : Set X)
    (hV : MeasurableSet V) (Z η g : X → ℝ) (k A J : ℝ)
    (hA : 0 ≤ A) (hone : ∀ᵐ x ∂μ.restrict U, η x = 1)
    (hcut : ∀ᵐ x ∂μ, if x ∈ V then (η x)^2 + g x ≤ 1 + J else (η x)^2 + g x = 0)
    (h₆ : Integrable (fun x => (η x * Real.exp (k * Z x))^6) μ)
    (houter : IntegrableOn (fun x => Real.exp (2 * k * Z x)) V μ)
    (hcost : Integrable (fun x => Real.exp (2*k*Z x) * ((η x)^2 + g x)) μ)
    (hgain : (∫ x, (η x * Real.exp (k * Z x))^6 ∂μ) ^ (1/3 : ℝ) ≤
      A * k^2 * ∫ x, Real.exp (2*k*Z x) * ((η x)^2 + g x) ∂μ) :
    (∫ x in U, Real.exp (6 * k * Z x) ∂μ) ^ (1/3 : ℝ) ≤
      A * k^2 * (1+J) * ∫ x in V, Real.exp (2*k*Z x) ∂μ := by
  have hid : (∫ x in U, Real.exp (6*k*Z x) ∂μ) =
      ∫ x in U, (η x * Real.exp (k * Z x))^6 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hone] with x hx
    rw [hx, one_mul, ← Real.exp_nat_mul]
    congr 1
    ring
  have hle := (Real.rpow_le_rpow (integral_nonneg fun x => (Real.exp_pos _).le)
    (hid.trans_le (setIntegral_le_integral h₆ (Eventually.of_forall fun x => by positivity))) (by norm_num : 0 ≤ (1/3 : ℝ))).trans hgain
  let f := fun x => (1+J) * Real.exp (2*k*Z x)
  have hif : Integrable (V.indicator f) μ := (integrable_indicator_iff hV).2 (houter.const_mul _)
  have hc : (∫ x, Real.exp (2*k*Z x) * ((η x)^2 + g x) ∂μ) ≤ ∫ x, V.indicator f x ∂μ := by
    apply integral_mono_ae hcost hif
    filter_upwards [hcut] with x hx
    by_cases hy : x ∈ V
    · rw [ite_eq_left hy] at hx
      rw [Set.indicator_of_mem hy]
      exact (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    · rw [ite_eq_right hy] at hx
      rw [hx, mul_zero, Set.indicator_of_notMem hy]
  rw [integral_indicator hV] at hc
  change _ ≤ ∫ x in V, (1+J)*Real.exp (2*k*Z x) ∂μ at hc
  rw [integral_const_mul] at hc
  exact hle.trans ((mul_le_mul_of_nonneg_left hc (mul_nonneg hA (sq_nonneg k))).trans_eq (by ring))

/-- A uniform compact ceiling obtained from the cutoff tests used on the
graph, an L² starting bound, and finite individual upper bounds. The
cutoff-gradient cost may grow like 4^(m+n) on the nested patches. -/
theorem exists_patch_upper_of_cutoff_estimates {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (k₀ A J L : ℝ) (hk : 1 ≤ k₀) (hA : 0 ≤ A) (hJ : 0 ≤ J) :
    ∃ B : ℝ, ∀ (μ : Measure X) [μ.IsOpenPosMeasure] (Z : X → ℝ)
      (U : ℕ → Set X) (D : ℕ → ℕ → Set X), (∀ m, IsOpen (U m)) → (∀ m, ContinuousOn Z (U m)) →
      (∀ m, μ (U m) < ⊤) → (∀ m n, U m ⊆ D m n) → (∀ m, D m 0 ⊆ U (m+1)) →
      (∀ m n, MeasurableSet (D m n)) → (∃ M : ℝ, ∀ m, ∀ x ∈ U m, Z x ≤ M) →
      (∀ m, IntegrableOn (fun x => Real.exp (2 * Z x)) (D m 0) μ) →
      (∀ m, (∫ x in D m 0, Real.exp (2 * Z x) ∂μ) ≤ Real.exp L) →
      let k := fun n : ℕ => k₀ * (3:ℝ)^n
      (∀ m n, IntegrableOn (fun x => Real.exp (2*k n*Z x)) (D m n) μ) →
      (∀ m n, ∃ η g : X → ℝ, (∀ᵐ x ∂μ.restrict (D m (n+1)), η x = 1) ∧
        (∀ᵐ x ∂μ, if x ∈ D m n then (η x)^2 + g x ≤ 1 + J * (4:ℝ)^(m+n) else (η x)^2 + g x = 0) ∧
        Integrable (fun x => (η x * Real.exp (k n * Z x))^6) μ ∧
        Integrable (fun x => Real.exp (2*k n*Z x) * ((η x)^2 + g x)) μ ∧
        (∫ x, (η x * Real.exp (k n * Z x))^6 ∂μ) ^ (1/3 : ℝ) ≤
          A * (k n)^2 * ∫ x, Real.exp (2*k n*Z x) * ((η x)^2 + g x) ∂μ) →
      ∀ x ∈ U 0, Z x ≤ B := by
  let P := 1 + A*k₀^2*(1+J)
  have hP : 1 ≤ P := le_add_of_nonneg_right (by positivity)
  have hp₀ : 0 < P := zero_lt_one.trans_le hP
  obtain ⟨B, hB⟩ := exists_patch_upper_from_power_gains (X := X) (2*k₀) (Real.log P) (Real.log 4)
    (Real.log 36) L (by linarith only [hk]) (Real.log_nonneg hP) (Real.log_nonneg (by norm_num))
    (Real.log_nonneg (by norm_num))
  refine ⟨B, ?_⟩
  intro μ _ Z U D ho hZ hfin hUD houter hm hind hi₂ hbase k hi hgain
  apply hB μ Z U D ho hZ hfin hUD houter (fun m => hm m 0) hind hi₂ hbase
  · intro m n
    simpa only [k, mul_assoc] using hi m n
  · intro m n
    obtain ⟨η, g, hone, hcut, h₆, hcost, hpow⟩ := hgain m n
    have hh := patch_moment_gain_of_cutoff μ (D m (n+1)) (D m n) (hm _ _) Z η g
      (k n) A (J*4^(m+n)) hA hone hcut h₆ (hi m n) hcost hpow
    have heq : (2*k₀) * (3:ℝ)^(n+1) = 6 * k n := by dsimp only [k]; rw [pow_succ]; ring
    dsimp only
    rw [heq]
    apply hh.trans
    have hr : Real.exp (Real.log P + Real.log 4 * m + Real.log 36 * n) =
        P * (4:ℝ)^m * (36:ℝ)^n := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hp₀, mul_comm (Real.log 4), mul_comm (Real.log 36),
        Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<4), Real.exp_log (by norm_num : (0:ℝ)<36)]
    rw [hr, show (2*k₀)*(3:ℝ)^n = 2*k n by dsimp only [k]; ring]
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun x => (Real.exp_pos _).le)
    have hfactor : 1 + J * (4:ℝ)^(m+n) ≤ (1+J) * ((4:ℝ)^m * 4^n) := by
      rw [pow_add]
      linarith only [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ)≤4) (n := m)) (one_le_pow₀ (by norm_num : (1:ℝ)≤4) (n := n))]
    have hpow' : (3:ℝ)^(n*2) * 4^n = (36:ℝ)^n := by
      rw [Nat.mul_comm, pow_mul, ← mul_pow]
      norm_num
    calc
      _ ≤ A * (k n)^2 * ((1+J) * ((4:ℝ)^m * 4^n)) := mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ = (A*k₀^2*(1+J)) * 4^m * 36^n := by
        rw [← hpow', pow_mul]
        dsimp only [k]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [P]; linarith : A*k₀^2*(1+J) ≤ P) (by positivity)) (by positivity)

/-- A pointwise ceiling on the prescribed scalar and the closed height floor
bound the gradient of the first profile via the exact implicit relation. -/
theorem slope_le_of_prescribed_ceiling (g : CovariantTensor) (scale floor B : ℝ) (hs : 0 < scale)
    (j : Input) (hf : floor ≤ height g scale hs j) (hB : j.1 ≤ B) :
    Real.sqrt (slopeNormSq g j) ≤ Real.exp (4*(B-floor)) / profileLapse scale floor := by
  let q := slopeNormSq g j
  let t := height g scale hs j
  let l := profileLapse scale t
  have hq : 0 ≤ q := le_max_left _ _
  have hl : 0 < l := profileLapse_pos _ _
  have hroot := profileRootDenominator_eq_exp hq (height_eq_residual g scale hs j)
  have hw : l * Real.sqrt q ≤ profileRootDenominator scale t q := by
    apply (sq_le_sq₀ (mul_nonneg hl.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    change (l * Real.sqrt q)^2 ≤ (Real.sqrt (1 + l^2*q))^2
    rw [mul_pow, Real.sq_sqrt hq, Real.sq_sqrt (by positivity)]
    linarith
  apply (le_div_iff₀ (profileLapse_pos _ _)).2
  rw [mul_comm]
  calc
    _ ≤ l * Real.sqrt q := mul_le_mul_of_nonneg_right (profileLapse_monotone hs.le hf) (Real.sqrt_nonneg _)
    _ ≤ _ := hw.trans (hroot.le.trans (Real.exp_le_exp.mpr (by change 4 * (j.1 - t) ≤ _; linarith only [hf,hB])))

end JSPPenrose.FixedProfileJet

