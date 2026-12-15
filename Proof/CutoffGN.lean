module
public import EllipticPdes.Regularity.Caccioppoli
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import EllipticPdes.Embedding.Morrey
public import JSPPenrose.HalfSpaceScalarEnergy
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped ContDiff NNReal

namespace JSPPenrose.ZenodoInterpolation

private theorem seventh_young {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    8 * a ^ 7 * b ≤ a ^ 8 / 4 + (8 * 32 ^ 7) * b ^ 8 := by
  by_cases h : 32 * b ≤ a
  · have e := mul_le_mul_of_nonneg_left h (pow_nonneg ha 7)
    nlinarith only [e, pow_nonneg hb 8]
  · have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha (le_of_not_ge h) 7) hb
    nlinarith only [e, pow_nonneg ha 8]

private theorem sixth_young {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    7 * a ^ 6 * b ≤ a ^ 8 / 4 + (7 * 28 ^ 3) * b ^ 4 := by
  by_cases h : 28 * b ≤ a ^ 2
  · have e := mul_le_mul_of_nonneg_left h (pow_nonneg ha 6)
    nlinarith only [e, pow_nonneg hb 4]
  · have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg a) (le_of_not_ge h) 3) hb
    nlinarith only [e, pow_nonneg ha 8]

private theorem flux_bound (u k v dk dv M : ℝ) (hu : |u| ≤ M) :
    -(u * (8 * k ^ 7 * dk * v ^ 7 + 7 * k ^ 8 * v ^ 6 * dv)) ≤
      (k * v) ^ 8 / 2 + (8 * 32 ^ 7) * (M * dk) ^ 8 + (7 * 28 ^ 3) * (M * k ^ 2 * dv) ^ 4 := by
  have hM := (abs_nonneg u).trans hu
  have h₁ := seventh_young (abs_nonneg (k * v)) (mul_nonneg hM (abs_nonneg dk))
  have h₂ := sixth_young (abs_nonneg (k * v)) (mul_nonneg (mul_nonneg hM (sq_nonneg k)) (abs_nonneg dv))
  have upper : -(u * (8 * k ^ 7 * dk * v ^ 7 + 7 * k ^ 8 * v ^ 6 * dv)) ≤
      M * (8 * |k| ^ 7 * |dk| * |v| ^ 7 + 7 * |k| ^ 8 * |v| ^ 6 * |dv|) := by
    calc
      _ ≤ |u| * |8 * k ^ 7 * dk * v ^ 7 + 7 * k ^ 8 * v ^ 6 * dv| := by rw [←abs_mul]; exact neg_le_abs _
      _ ≤ M * (|8 * k ^ 7 * dk * v ^ 7| + |7 * k ^ 8 * v ^ 6 * dv|) :=
        mul_le_mul hu (abs_add_le ..) (abs_nonneg _) hM
      _ = _ := by simp only [abs_mul, abs_pow]; norm_num
  simp only [abs_mul, mul_pow] at h₁ h₂ ⊢
  rw [show |k| ^ 8 = k ^ 8 by simpa using (Even.pow_abs (by decide : Even 8) k),
      show |v| ^ 8 = v ^ 8 by simpa using (Even.pow_abs (by decide : Even 8) v),
      show |dk| ^ 8 = dk ^ 8 by simpa using (Even.pow_abs (by decide : Even 8) dk)] at h₁
  rw [show |k| ^ 8 = k ^ 8 by simpa using (Even.pow_abs (by decide : Even 8) k),
      show |v| ^ 8 = v ^ 8 by simpa using (Even.pow_abs (by decide : Even 8) v),
      show |dv| ^ 4 = dv ^ 4 by simpa using (Even.pow_abs (by decide : Even 4) dv)] at h₂
  rw [show |k| ^ 8 = k ^ 8 by simpa using (Even.pow_abs (by decide : Even 8) k)] at upper
  rw [(by decide : Even 6).pow_abs k] at h₂
  nlinarith only [h₁,h₂,upper]


abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma partial_power {d : ℕ} {φ : E d → ℝ} (j : Fin d) (n : ℕ)
    (hφ : Differentiable ℝ φ) (x : E d) :
    partialD j (fun y => φ y ^ n) x = n * (φ x ^ (n-1)) * partialD j φ x := by
  unfold partialD
  rw [fderiv_fun_pow n (hφ x)]
  simp [nsmul_eq_mul, mul_assoc]

/-- The same integration estimate applies to the whole chart and Dirichlet half-chart. -/
private theorem cutoff_gradient_of_parts {d : ℕ} {μ : Measure (E d)} [IsFiniteMeasureOnCompacts μ] (j : Fin d) (u η : E d → ℝ)
    (hu : ContDiff ℝ 2 u) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (parts : ∀ φ : E d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∫ x, u x * partialD j φ x ∂μ) = -(∫ x, partialD j u x * φ x ∂μ))
    {M : ℝ} (hM : ∀ᵐ x ∂μ, x ∈ tsupport η → |u x| ≤ M) :
    (∫ x, (η x * partialD j u x) ^ 8 ∂μ) ≤
      (16 * 32 ^ 7) * (∫ x, (M * partialD j η x) ^ 8 ∂μ) +
      (14 * 28 ^ 3) * (∫ x, (M * η x ^ 2 * partialD j (partialD j u) x) ^ 4 ∂μ) := by
  let v := partialD j u
  let w := partialD j v
  let k := partialD j η
  have hv : ContDiff ℝ 1 v :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hw : Continuous w :=
    (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hk : Continuous k :=
    (hη.continuous_fderiv (by norm_num)).clm_apply continuous_const
  let φ : E d → ℝ := fun x => η x ^ 8 * v x ^ 7
  have hφ : ContDiff ℝ 1 φ := (hη.pow 8).mul (hv.pow 7)
  have hv' := hv.differentiable (by norm_num)
  have hη' := hη.differentiable (by norm_num)
  have derivφ (x : E d) : partialD j φ x =
      8 * η x ^ 7 * k x * v x ^ 7 + 7 * η x ^ 8 * v x ^ 6 * w x := by
    dsimp only [φ]
    rw [EllipticPdes.Regularity.partialD_mul (η := fun y => η y ^ 8) (φ := fun y => v y ^ 7)
      (hη'.pow 8) (hv'.pow 7) j]
    simp only [partial_power j 8 hη' x, partial_power j 7 hv' x, Nat.cast_ofNat,
      show 8-1=7 by decide, show 7-1=6 by decide, k, w]
    ring
  have off {x : E d} (hx : x ∉ tsupport η) : η x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have offk {x : E d} (hx : x ∉ tsupport η) : k x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_partialD_subset j η h))
  have oncut (g : E d → ℝ) (hg : Continuous g) (hzero : ∀ x ∉ tsupport η, g x = 0) :
      Integrable g μ := hg.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hc <| by
          intro x hx
          by_contra hxt
          exact hx (hzero x hxt))
  let T : E d → ℝ := fun x => (η x * v x) ^ 8
  let D : E d → ℝ := fun x => (M * k x) ^ 8
  let H : E d → ℝ := fun x => (M * η x ^ 2 * w x) ^ 4
  have hT : Integrable T μ := oncut _ ((hη.continuous.mul hv.continuous).pow 8)
    (by intro x hx; simp [T,off hx])
  have hD : Integrable D μ := oncut _ ((continuous_const.mul hk).pow 8)
    (by intro x hx; simp [D,offk hx])
  have hH : Integrable H μ := oncut _ (((continuous_const.mul (hη.continuous.pow 2)).mul hw).pow 4)
    (by intro x hx; simp [H,off hx])
  have hφsupp : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact hc (by
    intro x hx
    by_contra hn
    exact hx (by simp [φ,off hn]))
  have hq : Integrable (fun x => u x * partialD j φ x) μ := oncut _
    (hu.continuous.mul ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const))
    (by intro x hx; simp [derivφ,off hx])
  have hibp := parts φ hφ hφsupp
  change (∫ x, u x * partialD j φ x ∂μ) = -(∫ x, v x * φ x ∂μ) at hibp
  have hvφ : (fun x => v x * φ x) = T := funext fun x => by dsimp only [φ,T]; ring
  rw [hvφ] at hibp
  have hpoint : ∀ᵐ x ∂μ, -(u x * partialD j φ x) ≤
      (1/2 : ℝ) * T x + (8 * 32 ^ 7) * D x + (7 * 28 ^ 3) * H x := by
    filter_upwards [hM] with x hMx
    rw [derivφ]
    by_cases hx : x ∈ tsupport η
    · simpa only [T,D,H,div_eq_inv_mul, mul_one] using
        flux_bound (u x) (η x) (v x) (k x) (w x) M (hMx hx)
    · simp [off hx,offk hx,T,D,H]
  have hbd := integral_mono_ae hq.neg
    (((hT.const_mul (1/2 : ℝ)).add (hD.const_mul (8 * 32 ^ 7))).add (hH.const_mul (7 * 28 ^ 3))) hpoint
  simp only [Pi.add_apply,Pi.neg_apply] at hbd
  have hsplit := integral_add ((hT.const_mul (1/2 : ℝ)).add (hD.const_mul (8 * 32 ^ 7))) (hH.const_mul (7 * 28 ^ 3))
  simp only [Pi.add_apply] at hsplit
  rw [integral_neg,hibp,neg_neg, hsplit,
      integral_add (hT.const_mul (1/2 : ℝ)) (hD.const_mul (8 * 32 ^ 7)),
      integral_const_mul, integral_const_mul, integral_const_mul] at hbd
  change (∫ x, T x ∂μ) ≤ (16 * 32 ^ 7) * (∫ x, D x ∂μ) + (14 * 28 ^ 3) * (∫ x, H x ∂μ)
  linarith

/-- The cutoff gradient interpolation at p = 4, for each coordinate of a C² profile.
The local amplitude multiplies the highest derivative. No derivative bound is an input. -/
theorem cutoff_gradient_eighth {d : ℕ} (j : Fin d) (u η : E d → ℝ)
    (hu : ContDiff ℝ 2 u) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    {M : ℝ} (hM : ∀ x ∈ tsupport η, |u x| ≤ M) :
    (∫ x, (η x * partialD j u x) ^ 8) ≤
      (16 * 32 ^ 7) * (∫ x, (M * partialD j η x) ^ 8) +
      (14 * 28 ^ 3) * (∫ x, (M * η x ^ 2 * partialD j (partialD j u) x) ^ 4) := by
  apply cutoff_gradient_of_parts j u η hu hη hc _ (Filter.Eventually.of_forall hM)
  intro φ hφ hφc
  have hv : Continuous (partialD j u) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous
  have hk : Continuous (partialD j φ) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := EuclideanSpace.single j (1 : ℝ)) (f := u) (g := φ)
    ((hv.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    ((hu.continuous.mul hk).integrable_of_hasCompactSupport ((hasCompactSupport_partialD hφc j).mul_left))
    ((hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    (fun x _ => hu.differentiable (by norm_num) x) (fun x _ => hφ.differentiable (by norm_num) x)

/-- Centering the profile on the patch makes the coefficient of its fourth-power
Hessian integral proportional to the fourth power of its oscillation. -/
theorem centered_cutoff_interpolation {d : ℕ} (j : Fin d) (u η : E d → ℝ)
    (hu : ContDiff ℝ 2 u) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (center M : ℝ) (hosc : ∀ x ∈ tsupport η, |u x - center| ≤ M) :
    (∫ x, (η x * partialD j u x) ^ 8) ≤
      (16 * 32 ^ 7) * M ^ 8 * (∫ x, partialD j η x ^ 8) +
      (14 * 28 ^ 3) * M ^ 4 * (∫ x, (η x ^ 2 * partialD j (partialD j u) x) ^ 4) := by
  have h := cutoff_gradient_eighth j (fun x => u x - center) η
    (hu.sub contDiff_const) hη hc hosc
  have hv : partialD j (fun x => u x - center) = partialD j u := by
    funext x
    simp only [partialD, fderiv_sub_const]
  rw [hv] at h
  simp_rw [show ∀ x, (M * η x ^ 2 * partialD j (partialD j u) x) ^ 4 =
      M ^ 4 * (η x ^ 2 * partialD j (partialD j u) x) ^ 4 by intro x; ring,
    show ∀ x, (M * partialD j η x) ^ 8 = M ^ 8 * partialD j η x ^ 8 by intro x; ring] at h
  rw [integral_const_mul, integral_const_mul] at h
  linarith

/-- Absorption for a finite family of cutoff patches, allowing a different chart
and coordinate for each entry. A linear elliptic estimate bounds the local
Hessian energy by a fixed source budget plus the family's maximum eighth-power
gradient energy. The conclusion depends only on the fixed budgets. -/
theorem absorb_finite_patch_estimates {ι : Type*} {d : ℕ} (I : Finset ι) (hI : I.Nonempty)
    (j : ι → Fin d) (profile cutoff : ι → E d → ℝ) (center : ι → ℝ)
    (M D B K : ℝ) (hsmall : (14 * 28 ^ 3) * M ^ 4 * K ≤ 1/2)
    (hsmooth : ∀ i ∈ I, ContDiff ℝ 2 (profile i))
    (hcut : ∀ i ∈ I, ContDiff ℝ 1 (cutoff i))
    (hcompact : ∀ i ∈ I, HasCompactSupport (cutoff i))
    (hosc : ∀ i ∈ I, ∀ x ∈ tsupport (cutoff i), |profile i x - center i| ≤ M)
    (hcutEnergy : ∀ i ∈ I, (∫ x, partialD (j i) (cutoff i) x ^ 8) ≤ D)
    (hlinear : ∀ i ∈ I,
      (∫ x, (cutoff i x ^ 2 * partialD (j i) (partialD (j i) (profile i)) x) ^ 4) ≤
        B + K * I.sup' hI (fun l => ∫ x, (cutoff l x * partialD (j l) (profile l) x) ^ 8)) :
    ∀ i ∈ I, (∫ x, (cutoff i x * partialD (j i) (profile i) x) ^ 8) ≤
      2 * ((16 * 32 ^ 7) * M ^ 8 * D + (14 * 28 ^ 3) * M ^ 4 * B) := by
  let grad (i : ι) := ∫ x, (cutoff i x * partialD (j i) (profile i) x) ^ 8
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' hI grad
  have hmaxpos : 0 ≤ grad k := integral_nonneg fun _ => Even.pow_nonneg (by decide : Even 8) _
  have hess := hlinear k hk
  change _ ≤ B + K * I.sup' hI grad at hess
  rw [hmax] at hess
  have hinterp := centered_cutoff_interpolation (j k) (profile k) (cutoff k) (hsmooth k hk)
    (hcut k hk) (hcompact k hk) (center k) M (hosc k hk)
  change grad k ≤ _ at hinterp
  have h := hinterp.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hcutEnergy k hk) (by positivity))
    (mul_le_mul_of_nonneg_left hess (by positivity)))
  have ha := mul_le_mul_of_nonneg_right hsmall hmaxpos
  intro i hi
  have hle := Finset.le_sup' grad hi
  rw [hmax] at hle
  change grad i ≤ _
  linarith only [hle,h,ha]

/-- On the normalized three-dimensional unit ball the L⁴ Hessian controls the
absolute first derivative after fixing the oscillation of the scalar. The
mean-value theorem supplies a point with controlled derivative on each ray. -/
theorem exists_interior_partial_bound :
    ∃ C : ℝ≥0, ∀ (j : Fin 3) (u : E 3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) u →
      ∀ (center : E 3) (m M : ℝ), (∀ x ∈ Metric.ball center 1, |u x - m| ≤ M) →
      ∀ x ∈ Metric.ball center (1/2), |partialD j u x| ≤
        4 * M + C * (eLpNorm (fun y => ‖fderiv ℝ (partialD j u) y‖) 4
          (volume.restrict (Metric.ball center 1))).toReal := by
  obtain ⟨C, hC⟩ := EllipticPdes.Embedding.exists_holder_smooth (E := E 3) (F := ℝ)
    (μ := volume) (d := 3) (p := 4) finrank_euclideanSpace_fin (by decide) (by norm_num)
  refine ⟨C, ?_⟩
  intro j u hu center m M hvalue x hx
  let v := partialD j u
  have hholder := hC v (contDiff_partialD hu j) center (r := 1) (by norm_num)
  let e : E 3 := EuclideanSpace.single j 1
  let line (s : ℝ) := x + s • e
  have hdist (s : ℝ) : dist (line s) x = |s| := by
    simp [line,dist_eq_norm,norm_smul,e,PiLp.norm_single,Real.norm_eq_abs]
  have hline (s : ℝ) (hs : s ∈ Icc 0 (1/2 : ℝ)) : line s ∈ Metric.ball center 1 := by
    have := dist_triangle (line s) x center
    rw [hdist,abs_of_nonneg hs.1] at this
    change dist x center < 1/2 at hx
    change dist (line s) center < 1
    linarith [hs.2]
  have hzero : line 0 = x := by simp [line]
  have hxc : x ∈ Metric.ball center 1 := hzero ▸ hline 0 (by constructor <;> norm_num)
  have half_in : line (1/2) ∈ Metric.ball center 1 := hline _ (by constructor <;> norm_num)
  have hdline (s : ℝ) : HasDerivAt line e s := by
    change HasDerivAt (fun t : ℝ => x + t • e) e s
    rw [hasDerivAt_const_add_iff]
    simpa only [one_smul] using (hasDerivAt_id' s).smul_const e
  have hdcomp (s : ℝ) : HasDerivAt (fun t => u (line t)) (v (line s)) s :=
    (hu.differentiable (by simp) (line s)).hasFDerivAt.comp_hasDerivAt s (hdline s)
  obtain ⟨s, hs, hmean⟩ := exists_hasDerivAt_eq_slope (fun t => u (line t))
    (fun s => v (line s)) (a := 0) (b := 1/2) (by norm_num)
    ((continuous_iff_continuousAt.mpr fun s => (hdcomp s).continuousAt).continuousOn)
    (fun s _ => hdcomp s)
  simp only [hzero,sub_zero] at hmean
  have hval_diff : |u (line (1/2)) - u x| ≤ 2 * M := by
    calc
      _ = |(u (line (1/2))-m) + -(u x-m)| := by congr 1; ring
      _ ≤ |u (line (1/2))-m| + |-(u x-m)| := abs_add_le .. 
      _ ≤ 2 * M := by rw [abs_neg]; linarith [hvalue _ half_in,hvalue x hxc]
  have hsval : |v (line s)| ≤ 4 * M := by rw [hmean,abs_div]; norm_num; linarith
  have hstep : dist x (line s) ≤ 1 := by
    rw [dist_comm, hdist, abs_of_pos hs.1]; linarith [hs.2]
  have hd := hholder.dist_le_of_le hxc (hline s ⟨hs.1.le,hs.2.le⟩) hstep
  simp only [Real.dist_eq,Real.one_rpow,mul_one,NNReal.coe_mul,
    ENNReal.coe_toNNReal_eq_toReal] at hd
  norm_num at hd
  calc
    |v x| = |(v x - v (line s)) + v (line s)| := by rw [sub_add_cancel]
    _ ≤ |v x-v (line s)| + |v (line s)| := abs_add_le ..
    _ ≤ _ := by linarith only [hd,hsval]

private theorem halfspace_integral_partial_zero (j : Fin 3) (ψ : E 3 → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ)
    (hzero : ∀ x : E 3, x 0 = 0 → ψ x = 0) :
    (∫ x in {x : E 3 | 0 < x 0}, partialD j ψ x) = 0 := by
  let dir : CartesianPoint := Pi.single j 1
  let field (x : E 3) := ψ x • dir
  have hfield : ContDiff ℝ 1 field := hψ.smul contDiff_const
  have hsupp : HasCompactSupport field := HasCompactSupport.of_support_subset_isCompact hc (by
    intro x hx
    by_contra hn
    exact hx (by simp [field,image_eq_zero_of_notMem_tsupport hn]))
  have hnormal : ∀ x : E 3, x 0 = 0 → field x 0 = 0 := by
    intro x hx
    simp [field,hzero x hx]
  have hdiv := (integral_spatialDivergence_halfSpace_eq_zero field hsupp hfield.contDiffOn hnormal).2
  have heq (x : E 3) : spatialDivergence field x = partialD j ψ x := by
    have deriv := ((hψ.differentiable (by norm_num) x).hasFDerivAt.smul_const dir).fderiv
    unfold spatialDivergence
    change (∑ i : Fin 3, fderiv ℝ (fun t => ψ t • dir) x (spatialDirection i) i) = _
    rw [deriv]
    simp [dir, ContinuousLinearMap.smulRight_apply, Pi.single_apply, partialD, spatialDirection]
  simpa only [heq] using hdiv

/-- On the Dirichlet half-space the profile vanishes at the physical integration
boundary, so its flux produces the same eighth-power interpolation estimate. -/
theorem halfspace_cutoff_gradient_eighth (j : Fin 3) (u η : E 3 → ℝ)
    (hu : ContDiff ℝ 2 u) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (hzero : ∀ x : E 3, x 0 = 0 → u x = 0)
    {M : ℝ} (hM : ∀ x ∈ tsupport η, 0 < x 0 → |u x| ≤ M) :
    (∫ x in {y : E 3 | 0 < y 0}, (η x * partialD j u x) ^ 8) ≤
      (16 * 32 ^ 7) * (∫ x in {y : E 3 | 0 < y 0}, (M * partialD j η x) ^ 8) +
      (14 * 28 ^ 3) * (∫ x in {y : E 3 | 0 < y 0}, (M * η x ^ 2 * partialD j (partialD j u) x) ^ 4) := by
  have hmeas : MeasurableSet {y : E 3 | 0 < y 0} := measurableSet_lt measurable_const
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable
  apply cutoff_gradient_of_parts j u η hu hη hc _
    ((ae_restrict_mem (μ := volume) hmeas).mono fun x hx hxs => hM x hxs hx)
  intro φ hφ hφc
  have hv : Continuous (partialD j u) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous
  have hk : Continuous (partialD j φ) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hprod := halfspace_integral_partial_zero j (fun x => u x * φ x)
    ((hu.of_le (by norm_num)).mul hφ) hφc.mul_left (fun x hx => by rw [hzero x hx,zero_mul])
  rw [EllipticPdes.Regularity.partialD_mul (hu.differentiable (by norm_num)) (hφ.differentiable (by norm_num)) j] at hprod
  have split := integral_add (μ := volume.restrict {y : E 3 | 0 < y 0})
      (((hu.continuous.mul hk).integrable_of_hasCompactSupport
        ((hasCompactSupport_partialD hφc j).mul_left : HasCompactSupport (u * partialD j φ))).integrableOn)
      (((hv.mul hφ.continuous).integrable_of_hasCompactSupport
        (hφc.mul_left : HasCompactSupport (partialD j u * φ))).integrableOn)
  simp only [Pi.mul_apply] at split
  rw [split] at hprod
  linarith only [hprod]

#print axioms halfspace_cutoff_gradient_eighth
#print axioms cutoff_gradient_eighth
#print axioms centered_cutoff_interpolation
#print axioms absorb_finite_patch_estimates
#print axioms exists_interior_partial_bound

end JSPPenrose.ZenodoInterpolation
