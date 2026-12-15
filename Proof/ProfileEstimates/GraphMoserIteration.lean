module

public import ProfileEstimates.GraphSobolevPower

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Filter MeasureTheory Set
open scoped Topology

/-- The accumulated loss in the logarithmic moments is finite when the powers
triple and the logarithm of the cutoff cost grows linearly. -/
theorem log_moment_iteration (p a b : ℝ) (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (I : ℕ → ℝ) (hI : ∀ n, 0 < I n)
    (hstep : ∀ n : ℕ, (I (n+1)) ^ (1/3 : ℝ) ≤ Real.exp (a + b * n) * I n) :
    ∀ n : ℕ, I n ≤ Real.exp ((p * (3:ℝ)^n) * ((Real.log (I 0) + 3 * (a+b)) / p)) := by
  let m := fun n : ℕ => Real.log (I n) / (p * (3:ℝ)^n)
  let C := (a + b) / p
  have hC : 0 ≤ C := div_nonneg (add_nonneg ha hb) hp.le
  have hpow (n : ℕ) : (n : ℝ) ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h₁ : (1 : ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
      rw [Nat.cast_succ, pow_succ]
      linarith only [ih, h₁]
  have hinc (n : ℕ) : m (n+1) ≤ m n + C * (2 / 3 : ℝ)^n := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos (hI _) _) (hstep n)
    rw [Real.log_rpow (hI _), Real.log_mul (Real.exp_pos _).ne' (hI n).ne', Real.log_exp] at hh
    have hab : a + b * n ≤ (a + b) * (2:ℝ)^n := by
      nlinarith only [mul_le_mul_of_nonneg_left (hpow n) hb,
        mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)) ha]
    dsimp only [m, C]
    rw [pow_succ, div_pow]
    have hpn : (0:ℝ) < 3^n := by positivity
    field_simp [hp.ne', hpn.ne']
    nlinarith only [hh, hab]
  have htotal (n : ℕ) : m n + 3*C*(2/3:ℝ)^n ≤ m 0 + 3*C := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      linarith only [ih, hinc n]
  intro n
  have hmn : m n ≤ m 0 + 3*C := by
    linarith only [htotal n, mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (3:ℝ)) hC)
      (pow_nonneg (by norm_num : 0 ≤ (2/3:ℝ)) n)]
  change Real.log (I n) / (p * (3:ℝ)^n) ≤ Real.log (I 0) / (p * (3:ℝ)^0) + 3 * ((a+b)/p) at hmn
  rw [pow_zero, mul_one, ← mul_div_assoc, ← add_div] at hmn
  exact (Real.log_le_iff_le_exp (hI _)).1 (by simpa only [mul_comm (p * (3:ℝ)^n)] using (div_le_iff₀ (by positivity)).mp hmn)

/-- Turning uniform powers into a pointwise bound uses positive measure on
open sets. Each high value would persist on one positive-measure subset
common to all the domains in the iteration. -/
theorem pointwise_of_exp_moment_bounds {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    (Z : X → ℝ) (U : Set X) (hU : IsOpen U) (hZ : ContinuousOn Z U)
    (D : ℕ → Set X) (hUD : ∀ n, U ⊆ D n) (hfinite : μ U < ⊤)
    (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (ht : Tendsto p atTop atTop) (B : ℝ)
    (hi : ∀ n, IntegrableOn (fun x => Real.exp (p n * Z x)) (D n) μ)
    (hbound : ∀ n, (∫ x in D n, Real.exp (p n * Z x) ∂μ) ≤ Real.exp (p n * B)) :
    ∀ x ∈ U, Z x ≤ B := by
  intro x hx
  by_contra h
  obtain ⟨t, htB, htx⟩ := exists_between (lt_of_not_ge h)
  let V := U ∩ Z ⁻¹' Ioi t
  have hopen : IsOpen V := hZ.isOpen_inter_preimage hU isOpen_Ioi
  have hsub : V ⊆ U := inter_subset_left
  have hpos : 0 < μ V := hopen.measure_pos μ ⟨x, hx, htx⟩
  have hfin : μ V < ⊤ := (measure_mono hsub).trans_lt hfinite
  let c := (μ V).toReal
  have hc : 0 < c := ENNReal.toReal_pos hpos.ne' hfin.ne
  have heach (n : ℕ) : c ≤ Real.exp (p n * (B-t)) := by
    have hsmall : c * Real.exp (p n * t) ≤ ∫ x in V, Real.exp (p n * Z x) ∂μ := by
      have hic : IntegrableOn (fun _ : X => Real.exp (p n * t)) V μ := integrableOn_const hfin.ne
      have hmono := integral_mono_ae hic ((hi n).mono_set (hsub.trans (hUD n)))
        ((ae_restrict_mem hopen.measurableSet).mono fun y hy => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2.le (hp n)))
      simpa only [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul] using hmono
    have hmono := setIntegral_mono_set (hi n) (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun y hy => hUD n (hsub hy))
    have hfull := hsmall.trans (hmono.trans (hbound n))
    rw [mul_sub, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    exact hfull
  have hminus : Tendsto (fun n => p n * (B-t)) atTop atBot :=
    Filter.Tendsto.atTop_mul_const_of_neg (by linarith only [htB]) ht
  have hzero := Real.tendsto_exp_atBot.comp hminus
  exact (not_le_of_gt hc) (le_of_tendsto_of_tendsto' tendsto_const_nhds hzero heach)

/-- Iterate the interpolation inequality on increasing patches. An
individual finite upper bound disappears in the limit. -/
theorem absorb_patch_supremum {X : Type*} (U : ℕ → Set X) (Z : X → ℝ)
    (θ u v : ℝ) (hθ : 0 ≤ θ) (hθ' : θ < 1) (hv : 0 ≤ v)
    (hind : ∃ M : ℝ, ∀ n, ∀ x ∈ U n, Z x ≤ M)
    (hstep : ∀ n : ℕ, ∀ M : ℝ, (∀ x ∈ U (n+1), Z x ≤ M) →
      ∀ x ∈ U n, Z x ≤ θ * M + u + v * n) :
    ∀ x ∈ U 0, Z x ≤ (u + θ * (v / (1-θ))) / (1-θ) := by
  let b := v / (1-θ)
  let a := (u + θ*b) / (1-θ)
  let H := fun n : ℕ => a + b * n
  have ht : 0 < 1-θ := sub_pos.mpr hθ'
  have hb : 0 ≤ b := div_nonneg hv ht.le
  have ha : a * (1-θ) = u + θ*b := div_mul_cancel₀ _ ht.ne'
  have hbb : b * (1-θ) = v := div_mul_cancel₀ _ ht.ne'
  have hid (n : ℕ) : θ * H (n+1) + u + v*n = H n := by
    dsimp only [H]
    rw [Nat.cast_succ]
    nlinarith only [ha, congrArg (fun z : ℝ => z * n) hbb]
  obtain ⟨M, hM⟩ := hind
  let e := max 0 (M-a)
  have hstart (n : ℕ) : M ≤ H n + e := by
    dsimp only [H, e]
    linarith only [le_max_right 0 (M-a), mul_nonneg hb (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
  have hall (i : ℕ) : ∀ n, ∀ x ∈ U n, Z x ≤ H n + θ^i * e := by
    induction i with
    | zero =>
      intro n x hx
      simpa using (hM n x hx).trans (hstart n)
    | succ i ih =>
      intro n x hx
      have h := hstep n _ (ih (n+1)) x hx
      rw [pow_succ]
      nlinarith only [h, hid n]
  intro x hx
  have hlim : Tendsto (fun i : ℕ => H 0 + θ^i * e) atTop (𝓝 (H 0)) := by
    simpa only [zero_mul, add_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ').mul_const e).const_add (H 0)
  have h := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun i => hall i 0 x hx)
  simpa only [H, Nat.cast_zero, mul_zero, add_zero] using h

/-- The local Moser iteration with an initial L² bound, even when the
energy inequality is only available from a higher power onward. The outer
patches U_m expand; D_m,n is the shrinking family linking U_(m+1) to U_m.
The log of the power-gain factor has at most linear growth in m and n.
All uniform constants precede the measure, the patches and the solution. -/
theorem exists_patch_upper_from_power_gains {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (p a b d L : ℝ) (hp : 2 ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    ∃ B : ℝ, ∀ (μ : Measure X) [μ.IsOpenPosMeasure] (Z : X → ℝ)
      (U : ℕ → Set X) (D : ℕ → ℕ → Set X),
      (∀ m, IsOpen (U m)) → (∀ m, ContinuousOn Z (U m)) → (∀ m, μ (U m) < ⊤) →
      (∀ m n, U m ⊆ D m n) → (∀ m, D m 0 ⊆ U (m+1)) → (∀ m, MeasurableSet (D m 0)) →
      (∃ M : ℝ, ∀ m, ∀ x ∈ U m, Z x ≤ M) →
      (∀ m, IntegrableOn (fun x => Real.exp (2 * Z x)) (D m 0) μ) →
      (∀ m, (∫ x in D m 0, Real.exp (2 * Z x) ∂μ) ≤ Real.exp L) →
      let power := fun n : ℕ => p * (3:ℝ)^n
      let I := fun m n => ∫ x in D m n, Real.exp (power n * Z x) ∂μ
      (∀ m n, IntegrableOn (fun x => Real.exp (power n * Z x)) (D m n) μ) →
      (∀ m n : ℕ, (I m (n+1)) ^ (1/3 : ℝ) ≤ Real.exp (a + b*m + d*n) * I m n) →
      ∀ x ∈ U 0, Z x ≤ B := by
  let θ := (p-2)/p
  let u := (L + 3*(a+d))/p
  let v := 3*b/p
  have hp₀ : 0 < p := by linarith only [hp]
  have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hp) hp₀.le
  have hθ' : θ < 1 := (div_lt_one hp₀).2 (by linarith)
  have hv : 0 ≤ v := div_nonneg (by positivity) hp₀.le
  refine ⟨(u + θ * (v / (1-θ))) / (1-θ), ?_⟩
  intro μ _ Z U D hopen hZ hfinite hUD houter hmeas hind hi₂ hbase power I hi hstep
  apply absorb_patch_supremum U Z θ u v hθ hθ' hv hind
  intro m M hM x hx
  have hI (n : ℕ) : 0 < I m n := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le) (hi m n)).2
    apply lt_of_lt_of_le ((hopen m).measure_pos μ ⟨x,hx⟩)
    exact measure_mono (fun y hy => ⟨(Real.exp_pos _).ne', hUD m n hy⟩)
  have hinit : I m 0 ≤ Real.exp ((p-2)*M + L) := by
    let c := Real.exp ((p-2)*M)
    have hminor := integral_mono_ae (hi m 0) ((hi₂ m).const_mul c)
      ((ae_restrict_mem (hmeas m)).mono fun y hy => by
        change Real.exp (power 0 * Z y) ≤ Real.exp ((p-2)*M) * Real.exp (2*Z y)
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp only [power, pow_zero, mul_one]
        nlinarith only [mul_le_mul_of_nonneg_left (hM y (houter m hy)) (sub_nonneg.mpr hp)])
    rw [integral_const_mul] at hminor
    rw [Real.exp_add]
    exact hminor.trans (mul_le_mul_of_nonneg_left (hbase m) (Real.exp_pos _).le)
  have hab : 0 ≤ a + b * m := add_nonneg ha (mul_nonneg hb (Nat.cast_nonneg _))
  have hpow := log_moment_iteration p (a+b*m) d hp₀ hab hd (I m) hI (hstep m)
  have hlim : Tendsto power atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3)).const_mul_atTop hp₀
  have hpoint := pointwise_of_exp_moment_bounds μ Z (U m) (hopen m) (hZ m) (D m) (hUD m) (hfinite m)
    power (fun n => mul_nonneg hp₀.le (pow_nonneg (by norm_num) n)) hlim _ (hi m) hpow x hx
  apply hpoint.trans
  have hlog := (Real.log_le_iff_le_exp (hI 0)).2 hinit
  dsimp only [θ,u,v]
  apply (div_le_iff₀ hp₀).2
  field_simp [hp₀.ne']
  nlinarith only [hlog]


end JSPPenrose.FixedProfileJet

