module
public import WeightedHeightIteration

/-! Remove the higher starting moment on the actual nested balls of §4.2. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Filter MeasureTheory Metric Set
open scoped Topology

private def outerRadius (r : ℝ) (m : ℕ) := r*(2-(1/2:ℝ)^m)
private def innerRadius (r : ℝ) (m n : ℕ) := outerRadius r m+r*(1/2:ℝ)^(m+1)*(1/2:ℝ)^n

private theorem radii {r : ℝ} (hr : 0<r) (m n : ℕ) :
    r ≤ outerRadius r m ∧ outerRadius r m ≤ innerRadius r m n ∧
    innerRadius r m n≤2*r ∧ innerRadius r m 0=outerRadius r (m+1) ∧
    innerRadius r m n-innerRadius r m (n+1)=(r/4)*(1/2:ℝ)^m*(1/2:ℝ)^n := by
  have hm : 0<(1/2:ℝ)^m := by positivity
  have hn : 0<(1/2:ℝ)^n := by positivity
  have hm' : (1/2:ℝ)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hn' : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  dsimp only [outerRadius,innerRadius]
  rw [pow_succ (1/2:ℝ) m,pow_succ (1/2:ℝ) n,pow_zero,mul_one]
  refine ⟨?_,?_,?_,by ring,by ring⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hm' hr.le]
  · have h : 0≤r*((1/2:ℝ)^m*(1/2))*(1/2:ℝ)^n := by positivity
    linarith only [h]
  · nlinarith only [mul_le_mul_of_nonneg_left hn' (mul_pos hr hm).le,mul_pos hr hm]

private theorem cutoff_cost {r C j₀ : ℝ} (hr : 0<r) (hC : 0≤C) (hj : 1≤j₀) (m n : ℕ) :
    C*(j₀*(11/10:ℝ)^n)^2*(1+((innerRadius r m n-innerRadius r m (n+1))⁻¹)^2) ≤
      max 1 (C*j₀^2*(1+(4/r)^2))*(4:ℝ)^m*(16:ℝ)^n := by
  have hgap := (radii hr m n).2.2.2.2
  have hinv : (innerRadius r m n-innerRadius r m (n+1))⁻¹=(4/r)*2^m*2^n := by
    rw [hgap]
    simp only [mul_inv_rev,← inv_pow,inv_div,div_one]
    ring
  rw [hinv]
  have hj₀ := zero_lt_one.trans_le hj
  have hpow : (11/10:ℝ)^n≤2^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hJM := pow_le_pow_left₀ (mul_nonneg hj₀.le (by positivity))
    (mul_le_mul_of_nonneg_left hpow hj₀.le) 2
  have hM : (1:ℝ)≤(2^m:ℝ)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hN : (1:ℝ)≤(2^n:ℝ)^2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hMN := one_le_mul_of_one_le_of_one_le hM hN
  have hnoise : 1+(4/r*2^m*2^n)^2 ≤ (1+(4/r)^2)*((2^m:ℝ)^2*(2^n:ℝ)^2) := by
    linarith only [hMN]
  calc
    _ ≤ C*(j₀*2^n)^2*((1+(4/r)^2)*((2^m:ℝ)^2*(2^n:ℝ)^2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hJM hC) hnoise (by positivity) (by positivity)
    _ = (C*j₀^2*(1+(4/r)^2))*(4:ℝ)^m*(16:ℝ)^n := by
      rw [show (4:ℝ)^m=((2:ℝ)^m)^2 by rw [pow_right_comm]; norm_num,
        show (16:ℝ)^n=((2:ℝ)^n)^4 by rw [pow_right_comm]; norm_num]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

/-- The weighted L² energy in (15) and the local power step on page 10 give a
uniform pointwise upper bound on the ball of half radius. The measure, centre
and scalar may vary after the constant is chosen. Both the high starting
moment and the individual compact supremum are eliminated in the proof. -/
theorem local_ceiling_from_weighted_ball_energy (r j₀ C mass : ℝ)
    (hr : 0<r) (hj : 1≤j₀) (hC : 0≤C) :
    ∃ B : ℝ, ∀ (μ : Measure SpatialPoint) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
      (x : SpatialPoint) (Z : SpatialPoint → ℝ), ContinuousOn Z (closedBall x (2*r)) →
      (∫ y in closedBall x (2*r), Real.exp (2*Z y) ∂μ) ≤ mass →
      (∀ j≥j₀, ∀ u v : ℝ, r≤u → u<v → v≤2*r →
        (∫ y in ball x u, Real.exp ((11/5:ℝ)*j*Z y) ∂μ)^(10/11:ℝ) ≤
          C*j^2*(1+((v-u)⁻¹)^2)*(∫ y in ball x v, Real.exp (2*j*Z y) ∂μ)) →
      ∀ y∈ball x r, Z y≤B := by
  let A := max 1 (C*j₀^2*(1+(4/r)^2))
  let L := Real.log (max 1 mass)
  have hA : 1≤A := le_max_left _ _
  have hM : 0<max 1 mass := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨B,hB⟩ := ceiling_of_weighted_height_moments (X:=SpatialPoint) (2*j₀)
    (Real.log A) (Real.log 4) (Real.log 16) L (by linarith)
    (Real.log_nonneg hA) (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  refine ⟨B,?_⟩
  intro μ _ _ x Z hZ hmass step
  let P := closedBall x (2*r)
  let U := fun m => ball x (outerRadius r m)
  let D := fun m n => ball x (innerRadius r m n)
  have compactP : IsCompact P := isCompact_closedBall _ _
  have dsub (m n : ℕ) : D m n⊆P := (ball_subset_ball (radii hr m n).2.2.1).trans ball_subset_closedBall
  have ud (m n : ℕ) : U m⊆D m n := ball_subset_ball (radii hr m n).2.1
  have usub (m : ℕ) : U m⊆P := (ud m 0).trans (dsub m 0)
  have hi (t : ℝ) : IntegrableOn (fun y => Real.exp (t*Z y)) P μ :=
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hZ)).integrableOn_compact compactP
  obtain ⟨M,hupper⟩ := compactP.bddAbove_image hZ
  have bound := hB μ Z U D (fun _ => isOpen_ball) (fun m => hZ.mono (usub m))
    (fun m => (measure_mono (usub m)).trans_lt compactP.measure_lt_top) ud
    (fun m => ball_subset_ball (radii hr m 0).2.2.2.1.le)
    (fun _ => measurableSet_ball) ⟨M,fun m y hy => hupper ⟨y,usub m hy,rfl⟩⟩
    (fun m => (hi 2).mono_set (dsub m 0)) (fun m => by
      rw [show Real.exp L=max 1 mass from Real.exp_log hM]
      exact (setIntegral_mono_set (s:=D m 0) (hi 2) (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Eventually.of_forall fun _ hy => dsub m 0 hy)).trans (hmass.trans (le_max_right _ _)))
    (fun m n => (hi _).mono_set (dsub m n)) (fun m n => by
      let j := j₀*(11/10:ℝ)^n
      have hJ : j₀≤j := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ)≤11/10) (n:=n)) (zero_lt_one.trans_le hj).le
      have rad := radii hr m n
      have s := step j hJ (innerRadius r m (n+1)) (innerRadius r m n)
        (rad.1.trans (radii hr m (n+1)).2.1)
        (sub_pos.mp (rad.2.2.2.2.trans_gt (by positivity))) rad.2.2.1
      have next : (2*j₀)*(11/10:ℝ)^(n+1)=(11/5:ℝ)*j := by dsimp [j]; rw [pow_succ]; ring
      have now : (2*j₀)*(11/10:ℝ)^n=2*j := by dsimp [j]; ring
      simp only [D,next,now]
      apply s.trans
      apply mul_le_mul_of_nonneg_right _ (setIntegral_nonneg measurableSet_ball (fun _ _ => (Real.exp_pos _).le))
      rw [Real.exp_add,Real.exp_add,Real.exp_log (zero_lt_one.trans_le hA),
        mul_comm (Real.log 4),mul_comm (Real.log 16),Real.exp_nat_mul,Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0:ℝ)<4),Real.exp_log (by norm_num : (0:ℝ)<16)]
      exact cutoff_cost hr hC hj m n)
  simpa only [U,outerRadius,pow_zero,show (2:ℝ)-1=1 by norm_num,mul_one] using bound

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.local_ceiling_from_weighted_ball_energy
