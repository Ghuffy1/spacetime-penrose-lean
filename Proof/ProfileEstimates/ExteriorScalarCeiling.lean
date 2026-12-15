module

public import ProfileEstimates.ActiveCompactCeiling
public import ProfileEstimates.DriftFreeScalarUpper

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open CoupledWarp ClosedFloorEstimates Filter Matrix MeasureTheory Set
open scoped Topology

/-- A ceiling on the support of the prepared tensor controls the entire
truncation. The single weak test is the actual canonical equation at the
specified cutoff. Its height and the final constant precede the fields. -/
theorem uniform_scalar_upper_from_tensor_support
    (scale δ τ ε size P B : ℝ) (hs : 0 < scale) (hδ : 0 < δ) (hτ : 0 < τ)
    (penalty : ℝ → ℝ) (hpen : ∀ t, 0 ≤ penalty t ∧ penalty t ≤ 1)
    (hoff : ∀ t, 1 ≤ t → penalty t = 0) :
    ∃ T : ℝ, 0 < T ∧ B < T ∧
      ∀ {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
        (μ : Measure X) [μ.IsOpenPosMeasure] (Ω : Set X) (_ : IsOpen Ω)
        (j : X → Input) (K : X → CovariantTensor) (s : ℝ) (ρ P₀ P₁ : X → ℝ),
      s < 4 → ContinuousOn (fun x => (j x).1) (closure Ω) →
      (∀ᵐ x ∂μ.restrict Ω, (K x ≠ 0 → (j x).1 ≤ B) ∧
        (∀ i ≠ (0 : SpatialIndex), (j x).2.2.1 i = 0) ∧
        (∀ i k, K x i k = K x k i) ∧
        (∀ i k, (j x).2.2.2 i k = (j x).2.2.2 k i) ∧ 0 < ρ x ∧
        size * (P₀ x + (1 - (denominator 1 scale hs (j x))⁻¹) * P₁ x) ∈ Icc 0 P) →
      (let work := fun x => scalarCutoffWork T scale hs s δ τ ε size (ρ x) (P₀ x) (P₁ x) penalty (K x) (j x)
       IntegrableOn work Ω μ ∧ (∫ x in Ω, work x ∂μ) = 0) →
      ∀ x ∈ closure Ω, (j x).1 ≤ T := by
  obtain ⟨M, hM, hcut⟩ := exists_high_cutoff_for_scalarLoad scale δ τ ε size P hs hδ hτ penalty hpen hoff
  let T := max M (B + 1)
  have hMT : M ≤ T := le_max_left _ _
  have hBT : B < T := (lt_add_one B).trans_le (le_max_right _ _)
  refine ⟨T, hM.trans_le hMT, hBT, ?_⟩
  intro X _ _ _ μ _ Ω hopen j K s ρ P₀ P₁ hs4 hZ hdata hweak
  let β := fun z => Real.smoothTransition (z - T)
  let work := fun x => scalarCutoffWork T scale hs s δ τ ε size (ρ x) (P₀ x) (P₁ x) penalty (K x) (j x)
  have hη : 0 < min 1 (4-s) := lt_min (by norm_num) (sub_pos.mpr hs4)
  have hpoint : ∀ᵐ x ∂μ.restrict Ω, 0 ≤ work x ∧ (T < (j x).1 → 0 < work x) := by
    filter_upwards [hdata] with x hx
    obtain ⟨hcore, ha, hK, hH, hρ, hcharge⟩ := hx
    let v := j x
    change 0 ≤ deriv β v.1 * _ + β v.1 * _ ∧ (T < v.1 → 0 < deriv β v.1 * _ + β v.1 * _)
    by_cases hlow : v.1 < T
    · have hb : β v.1 = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hlow.le)
      have hd : deriv β v.1 = 0 := by
        have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable_one (v.1-T)).hasDerivAt.comp
          v.1 ((hasDerivAt_id v.1).sub_const T)
        rw [show deriv β v.1 = deriv Real.smoothTransition (v.1-T) from
          by simpa only [β, Function.comp_def, id_eq, mul_one] using h.deriv]
        exact EllipticPdes.Extension.deriv_smoothTransition_eq_zero
          (fun h => (not_le_of_gt (sub_neg.mpr hlow)) h.1)
      simp only [hb, hd, zero_mul, add_zero]
      exact ⟨le_rfl, fun h => (hlow.asymm h).elim⟩
    · have hz : T ≤ v.1 := le_of_not_gt hlow
      have hzero : K x = 0 := by
        by_contra hn
        exact (not_lt_of_ge (hcore hn)) (hBT.trans_le hz)
      have hd := inv_pos.mpr (denominator_pos 1 scale hs v)
      have hd₁ : (denominator 1 scale hs v)⁻¹ ≤ 1 := by
        linarith only [orthonormal_axial_slope_square scale hs v ha, sq_nonneg (slopeVector 1 scale hs v 0)]
      have hχ := axialWeight_pos (profileSlope_bounds hs.le (height 1 scale hs v)).1 hd hd₁
      have hu : 0 < conformalWeight 1 scale hs v := by
        rw [conformalWeight_eq_prescribed_exponential]
        exact mul_pos (profileLapse_pos _ _) (Real.exp_pos _)
      have hgrad : 0 ≤ tensorPairing (weightedTensor 1 1 scale hs v) v.2.1 v.2.1 +
          v.2.1 ⬝ᵥ vectorLoad 1 (K x) scale hs s v := by
        rw [orthonormal_axial_weighted_principal_pairing scale hs v ha,
          orthonormal_axial_drift_pairing (K x) scale hs v s ha, hzero]
        simp only [Matrix.zero_apply, mul_zero, add_zero]
        positivity
      have hQ : 0 ≤ quadratic 1 (K x) scale hs v := by
        apply le_trans _ (orthonormal_axial_quadratic_controls_height (K x) scale hs v ha hK hH)
        positivity
      have hcap : 0 ≤ profileCapillarySlope scale (height 1 scale hs v) (slopeNormSq 1 v) :=
        div_nonneg (mul_nonneg (profileLapse_pos _ _).le (le_max_left _ _)) (Real.sqrt_nonneg _)
      have hsource := lt_of_lt_of_le (mul_pos (mul_pos hη hu)
        (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg hδ.le hQ) hρ)
          (div_nonneg (mul_nonneg (mul_pos hδ hτ).le hcap) (by norm_num))))
        (hcut 1 (K x) v s (ρ x) (P₀ x) (P₁ x) hs4.le (hMT.trans hz) hcharge.1 hcharge.2)
      have hβmono : Monotone β := fun _ _ h => Real.smoothTransition.monotone (sub_le_sub_right h T)
      have hflux := mul_nonneg (hβmono.deriv_nonneg (x := v.1)) hgrad
      exact ⟨add_nonneg hflux (mul_nonneg (Real.smoothTransition.nonneg _) hsource.le),
        fun h => add_pos_of_nonneg_of_pos hflux (mul_pos (Real.smoothTransition.pos_of_pos (sub_pos.mpr h)) hsource)⟩
  obtain ⟨hi, hbal⟩ := hweak
  have hae : work =ᵐ[μ.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hpoint.mono fun x hx => hx.1) hi).mp hbal
  apply continuous_le_on_closure_of_ae_le (measure := μ) hopen le_rfl hZ
  filter_upwards [hpoint, hae] with x hh hhzero
  exact le_of_not_gt fun hx => (hh.2 hx).ne' hhzero

/-- Uniform ellipticity of the actual second-equation principal relative to
the base metric. Both constants are fixed before choosing the solution jet. -/
theorem uniform_principal_of_height_floor_and_ceiling (scale F B : ℝ) (hs : 0 < scale) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ j : Input,
      F ≤ height 1 scale hs j → j.1 ≤ B →
      (∀ i ≠ (0 : SpatialIndex), j.2.2.1 i = 0) → ∀ V : CartesianPoint,
        let principal := tensorPairing (weightedTensor 1 1 scale hs j) V V
        c * axialPair 1 V V ≤ principal ∧ principal ≤ C * axialPair 1 V V := by
  let E := Real.exp (8 * (B-F))
  let a := min 1 (4 * E⁻¹ / (4+scale))
  let u₀ := Real.exp (2*F) * profileLapse scale F
  let U := Real.exp 1 * Real.exp (4*B-2*F)
  have hE : 0 < E := Real.exp_pos _
  have hs₄ : 0 < 4 + scale := by linarith
  have ha : 0 < a := lt_min one_pos (div_pos (mul_pos (by norm_num) (inv_pos.mpr hE)) hs₄)
  have ha₁ : a ≤ 1 := min_le_left _ _
  have hu₀ : 0 < u₀ := mul_pos (Real.exp_pos _) (profileLapse_pos _ _)
  have hU : 0 < U := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  refine ⟨4*u₀*a, by positivity, 4*U, by positivity, ?_⟩
  intro j hf hB haxis V principal
  let t := height 1 scale hs j
  let D := denominator 1 scale hs j
  let d := D⁻¹
  let p := profileSlope scale t
  let χ := axialWeight p d
  let u := conformalWeight 1 scale hs j
  have hq : 0 ≤ slopeNormSq 1 j := le_max_left _ _
  have hD₁ : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hq)
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  have hlog := height_eq_residual 1 scale hs j
  change t + Real.log D / 8 = j.1 at hlog
  have hDE : D ≤ E := by
    calc
      D = Real.exp (Real.log D) := (Real.exp_log hD).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by change F ≤ t at hf; linarith only [hf,hB,hlog])
  have hd₀ : E⁻¹ ≤ d := inv_anti₀ hD hDE
  have hd : 0 < d := inv_pos.mpr hD
  have hd₁ : d ≤ 1 := inv_le_one_of_one_le₀ hD₁
  obtain ⟨hp, hp'⟩ := profileSlope_bounds hs.le t
  change 0 ≤ p at hp
  change p ≤ scale at hp'
  have hden := axialDenominator_pos hp hd₁
  have hden' : 4+p*(1-d) ≤ 4+scale := by nlinarith only [hp', mul_nonneg hp hd.le]
  have haχ : a ≤ χ := (min_le_right _ _).trans
    (div_le_div₀ (mul_nonneg (by norm_num) hd.le)
      (mul_le_mul_of_nonneg_left hd₀ (by norm_num : (0:ℝ) ≤ 4)) hden hden')
  have hχ₁ : χ ≤ 1 := axialWeight_le_one hp hd₁
  have hsqrt : 1 ≤ Real.sqrt D := by
    calc
      (1:ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt hD₁
  have hlu : u₀ ≤ u := by
    have h := mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 2)))
      (profileLapse_monotone hs.le hf) (profileLapse_pos _ _).le (Real.exp_pos _).le
    exact h.trans (le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le (profileLapse_pos _ _).le) hsqrt)
  have huu : u ≤ U := conformalWeight_le_of_height_floor 1 scale hs j F B hf hB
  have hV : 0 ≤ axialPair 1 V V := by dsimp [axialPair]; nlinarith only [sq_nonneg (V 0),sq_nonneg (V 1),sq_nonneg (V 2)]
  have hVlo : a * axialPair 1 V V ≤ axialPair χ V V := by
    dsimp [axialPair]
    nlinarith only [mul_nonneg (sub_nonneg.mpr haχ) (sq_nonneg (V 0)),
      mul_nonneg (sub_nonneg.mpr ha₁) (sq_nonneg (V 1)),mul_nonneg (sub_nonneg.mpr ha₁) (sq_nonneg (V 2))]
  have hVhi : axialPair χ V V ≤ axialPair 1 V V := by
    dsimp [axialPair]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hχ₁) (sq_nonneg (V 0))]
  have heq : principal = 4*u*axialPair χ V V := weighted_principal_mixed scale hs j haxis V V
  rw [heq, mul_assoc (4*u₀)]
  exact ⟨mul_le_mul (mul_le_mul_of_nonneg_left hlu (by norm_num)) hVlo (mul_nonneg ha.le hV)
      (mul_nonneg (by norm_num) (hu₀.le.trans hlu)),
    mul_le_mul (mul_le_mul_of_nonneg_left huu (by norm_num)) hVhi ((mul_nonneg ha.le hV).trans hVlo) (by positivity)⟩

end JSPPenrose.FixedProfileJet
