module
public import ProfileEstimates.GraphMoserIteration

/-! The height iteration with the weighted Sobolev exponent 11/5 of §4.2. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Filter MeasureTheory Set
open scoped Topology

/-- Sum the losses for the actual ratio 11/10 in the exponential moments.
The tail after the nth step is affine in n times (10/11)^n. -/
theorem weighted_height_moment_iteration (p a d : ℝ) (hp : 0<p)
    (ha : 0≤a) (hd : 0≤d) (I : ℕ → ℝ) (hI : ∀ n, 0<I n)
    (step : ∀ n : ℕ, (I (n+1))^(10/11:ℝ) ≤ Real.exp (a+d*n)*I n) :
    ∀ n : ℕ, I n ≤ Real.exp ((p*(11/10:ℝ)^n)*((Real.log (I 0)+11*a+110*d)/p)) := by
  have accum (n : ℕ) : Real.log (I n)+11*a+110*d+11*d*n ≤
      (11/10:ℝ)^n*(Real.log (I 0)+11*a+110*d) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := Real.log_le_log (Real.rpow_pos_of_pos (hI _) _) (step n)
      rw [Real.log_rpow (hI _),Real.log_mul (Real.exp_pos _).ne' (hI n).ne',Real.log_exp] at h
      rw [Nat.cast_succ,pow_succ]
      linarith only [show (11/10:ℝ) *
        (Real.log (I n)+11*a+110*d+11*d*n) ≤ (11/10:ℝ) *
        ((11/10:ℝ)^n*(Real.log (I 0)+11*a+110*d)) from mul_le_mul_of_nonneg_left ih (by norm_num),h]
  intro n
  apply (Real.log_le_iff_le_exp (hI n)).mp
  rw [show p*(11/10:ℝ)^n*((Real.log (I 0)+11*a+110*d)/p) =
    (11/10:ℝ)^n*(Real.log (I 0)+11*a+110*d) by field_simp]
  linarith only [accum n,ha,hd,mul_nonneg hd (Nat.cast_nonneg n : 0≤(n:ℝ))]

/-- The lower weighted moment and the physical 11/10 gain on nested patches
give a pointwise ceiling uniform across solutions. Individual boundedness is
enough to absorb the high starting moment. -/
theorem ceiling_of_weighted_height_moments {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (p a b d L : ℝ) (hp : 2≤p) (ha : 0≤a) (hb : 0≤b) (hd : 0≤d) :
    ∃ B : ℝ, ∀ (μ : Measure X) [μ.IsOpenPosMeasure] (Z : X → ℝ)
      (U : ℕ → Set X) (D : ℕ → ℕ → Set X),
      (∀ m, IsOpen (U m)) → (∀ m, ContinuousOn Z (U m)) → (∀ m, μ (U m)<⊤) →
      (∀ m n, U m ⊆ D m n) → (∀ m, D m 0 ⊆ U (m+1)) → (∀ m, MeasurableSet (D m 0)) →
      (∃ M : ℝ, ∀ m, ∀ x∈U m, Z x≤M) →
      (∀ m, IntegrableOn (fun x => Real.exp (2*Z x)) (D m 0) μ) →
      (∀ m, (∫ x in D m 0, Real.exp (2*Z x) ∂μ)≤Real.exp L) →
      let power := fun n : ℕ => p*(11/10:ℝ)^n
      let I := fun m n => ∫ x in D m n, Real.exp (power n*Z x) ∂μ
      (∀ m n, IntegrableOn (fun x => Real.exp (power n*Z x)) (D m n) μ) →
      (∀ m n : ℕ, (I m (n+1))^(10/11:ℝ) ≤ Real.exp (a+b*m+d*n)*I m n) →
      ∀ x∈U 0, Z x≤B := by
  let θ := (p-2)/p
  let u := (L+11*a+110*d)/p
  let v := 11*b/p
  have hp₀ : 0<p := by linarith
  have hθ : 0≤θ := div_nonneg (sub_nonneg.mpr hp) hp₀.le
  have hθ' : θ<1 := (div_lt_one hp₀).mpr (by linarith)
  have hv : 0≤v := div_nonneg (by positivity) hp₀.le
  refine ⟨(u+θ*(v/(1-θ)))/(1-θ),?_⟩
  intro μ _ Z U D ho hZ hf hUD hDU hm hind hi₂ hbase power I hi step
  apply absorb_patch_supremum U Z θ u v hθ hθ' hv hind
  intro m M hM x hx
  have positiveMoment (n : ℕ) : 0<I m n := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) (hi m n)).2
    exact lt_of_lt_of_le ((ho m).measure_pos μ ⟨x,hx⟩)
      (measure_mono fun y hy => ⟨(Real.exp_pos _).ne',hUD m n hy⟩)
  have start : I m 0≤Real.exp ((p-2)*M+L) := by
    let c := Real.exp ((p-2)*M)
    have bound := integral_mono_ae (hi m 0) ((hi₂ m).const_mul c)
      ((ae_restrict_mem (hm m)).mono fun y hy => by
        change Real.exp (power 0*Z y) ≤ Real.exp ((p-2)*M)*Real.exp (2*Z y)
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp only [power,pow_zero,mul_one]
        nlinarith only [mul_le_mul_of_nonneg_left (hM y (hDU m hy)) (sub_nonneg.mpr hp)])
    rw [integral_const_mul] at bound
    rw [Real.exp_add]
    exact bound.trans (mul_le_mul_of_nonneg_left (hbase m) (Real.exp_pos _).le)
  have moments := weighted_height_moment_iteration p (a+b*m) d hp₀
    (add_nonneg ha (mul_nonneg hb (Nat.cast_nonneg _))) hd (I m) positiveMoment (step m)
  have diverges : Tendsto power atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<11/10)).const_mul_atTop hp₀
  have point := pointwise_of_exp_moment_bounds μ Z (U m) (ho m) (hZ m) (D m) (hUD m) (hf m)
    power (fun n => mul_nonneg hp₀.le (pow_nonneg (by norm_num) n)) diverges _ (hi m) moments x hx
  apply point.trans
  have hlog := (Real.log_le_iff_le_exp (positiveMoment 0)).mpr start
  dsimp only [θ,u,v]
  apply (div_le_iff₀ hp₀).mpr
  field_simp [hp₀.ne']
  nlinarith only [hlog]

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.weighted_height_moment_iteration
#print axioms JSPPenrose.FixedProfileJet.ceiling_of_weighted_height_moments
