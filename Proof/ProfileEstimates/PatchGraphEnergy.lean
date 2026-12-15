module

public import ProfileEstimates.ActiveCutoffEnergy

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open CoupledWarp ClosedFloorEstimates MeasureTheory Set
open scoped NNReal ENNReal

/-- The density of the squared exponential on the ordinary product graph,
relative to the base Riemannian volume in an orthonormal frame. -/
def graphExponentialDensity (j : Input) : ℝ :=
  Real.exp (2 * j.1) * Real.sqrt (1 + slopeNormSq 1 j)

/-- The graph of the scalar in the unwarped Riemannian product has metric
matrix identity plus the outer product of its differential in a base
orthonormal frame. Its determinant agrees with the density used above. -/
theorem ordinary_graph_metric_det (j : Input) :
    (1 + Matrix.vecMulVec j.2.2.1 j.2.2.1 : CovariantTensor).det = 1 + slopeNormSq 1 j := by
  have hq : 0 ≤ j.2.2.1 0 * j.2.2.1 0 + j.2.2.1 1 * j.2.2.1 1 + j.2.2.1 2 * j.2.2.1 2 :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  simp only [slopeNormSq, Matrix.one_mulVec, dotProduct, Fin.sum_univ_three, max_eq_right hq,
    Matrix.det_fin_three, Matrix.add_apply, Matrix.vecMulVec_apply]
  norm_num [Matrix.one_apply]
  ring

def ordinaryGraphWeight (j : Input) : ℝ≥0 :=
  ⟨Real.sqrt (1 + slopeNormSq 1 j), Real.sqrt_nonneg _⟩

/-- The base-density estimate is precisely a squared L² integral on the
ordinary graph with its determinant volume weight. -/
theorem graph_squareIntegral_of_density {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (j : X → Input) (hz : Measurable (fun x => (j x).1))
    (hq : Measurable (fun x => slopeNormSq 1 (j x)))
    (hi : Integrable (fun x => graphExponentialDensity (j x)) μ) :
    let γ := μ.withDensity (fun x => (ordinaryGraphWeight (j x) : ℝ≥0∞))
    MemLp (fun x => Real.exp (j x).1) 2 γ ∧
      (∫ x, (Real.exp (j x).1) ^ 2 ∂γ) = ∫ x, graphExponentialDensity (j x) ∂μ := by
  intro γ
  have hweight : Measurable (fun x => ordinaryGraphWeight (j x)) :=
    (Real.continuous_sqrt.measurable.comp (measurable_const.add hq)).subtype_mk
  have hproduct (x : X) : (ordinaryGraphWeight (j x) : ℝ) * Real.exp (j x).1 ^ 2 =
      graphExponentialDensity (j x) := by
    change Real.sqrt (1 + slopeNormSq 1 (j x)) * Real.exp (j x).1 ^ 2 =
      Real.exp (2 * (j x).1) * Real.sqrt (1 + slopeNormSq 1 (j x))
    rw [← Real.exp_nat_mul]
    exact mul_comm _ _
  have hI : Integrable (fun x => Real.exp (j x).1 ^ 2) γ := by
    apply (integrable_withDensity_iff_integrable_coe_smul hweight).2
    simpa only [smul_eq_mul, hproduct] using hi
  refine ⟨(memLp_two_iff_integrable_sq (Real.measurable_exp.comp hz).aestronglyMeasurable).2 hI, ?_⟩
  rw [integral_withDensity_eq_integral_smul hweight]
  exact integral_congr_ae (Filter.Eventually.of_forall hproduct)

/-- A positive lower bound for the source on the patch and the closed
height floor give comparison constants independent of the graph and tensor. -/
theorem exists_graph_density_bound (M scale delta capillarity epsilon r : ℝ)
    (hscale : 0 < scale) (hdelta : 0 < delta) (hcap : 0 < capillarity) (hr : 0 < r) :
    ∃ A > (0 : ℝ), ∃ B > (0 : ℝ), ∀ (j : Input) (K : CovariantTensor) (ρ : ℝ),
      -epsilon ≤ height 1 scale hscale j → r ≤ ρ → 0 ≤ quadratic 1 K scale hscale j →
      graphExponentialDensity j ≤ A + B * highValueTail M scale hscale delta capillarity ρ K j := by
  let b := min 1 (profileLapse scale (-epsilon))
  let c := min r (delta * capillarity / (2 * Real.exp 1))
  have hb : 0 < b := lt_min (by norm_num) (profileLapse_pos _ _)
  have hc : 0 < c := lt_min hr (by positivity)
  let L := Real.exp (2 * (M + 1) + 4 * (M + 1 + epsilon))
  let A := L / b
  let B := 1 / (c * b * b)
  have hA : 0 < A := div_pos (Real.exp_pos _) hb
  have hB : 0 < B := one_div_pos.mpr (by positivity)
  refine ⟨A, hA, B, hB, ?_⟩
  intro j K ρ hfloor hρ hQ
  let t := height 1 scale hscale j
  let q := slopeNormSq 1 j
  let l := profileLapse scale t
  let X := profileRootDenominator scale t q
  let S := profileCapillarySlope scale t q
  let G := graphExponentialDensity j
  let u := conformalWeight 1 scale hscale j
  let Q := quadratic 1 K scale hscale j
  have hq : 0 ≤ q := le_max_left _ _
  have hbl : b ≤ l := (min_le_right _ _).trans (profileLapse_monotone hscale.le hfloor)
  have hb1 : b ≤ 1 := min_le_left _ _
  have hl : 0 < l := profileLapse_pos _ _
  have hl1 : l ≤ Real.exp 1 := profileLapse_le_exp_one hscale t
  have hXsq : X ^ 2 = 1 + l ^ 2 * q := Real.sq_sqrt (by positivity)
  have hX1 : 1 ≤ X := calc
    1 = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ X := Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (sq_nonneg l) hq))
  have hX : 0 < X := zero_lt_one.trans_le hX1
  have hex : X = Real.exp (4 * (j.1 - t)) :=
    profileRootDenominator_eq_exp hq (height_eq_residual 1 scale hscale j)
  have htZ : t ≤ j.1 := by
    have h1 : Real.exp 0 ≤ Real.exp (4 * (j.1 - t)) := by rwa [Real.exp_zero, ← hex]
    have hn := Real.exp_le_exp.mp h1
    linarith only [hn]
  have hE : Real.exp (2 * j.1) ≤ Real.exp (2 * t) * X := by
    rw [hex, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [htZ])
  have hroot : b * Real.sqrt (1 + q) ≤ X := by
    have hsq1 := mul_self_le_mul_self hb.le hb1
    have hsql := mul_self_le_mul_self hb.le hbl
    have hrg := Real.sq_sqrt (show 0 ≤ 1 + q by linarith only [hq])
    apply (sq_le_sq₀ (mul_nonneg hb.le (Real.sqrt_nonneg _)) hX.le).mp
    rw [mul_pow, hrg, hXsq]
    nlinarith only [hsq1, mul_le_mul_of_nonneg_right hsql hq]
  have hG : b * G ≤ Real.exp (2 * j.1) * X := by
    change b * (Real.exp (2 * j.1) * Real.sqrt (1 + q)) ≤ _
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hroot (Real.exp_pos (2 * j.1)).le
  have hu : u = Real.exp (2 * t) * l * X := rfl
  by_cases hhigh : M + 1 ≤ j.1
  · have hS : 0 ≤ S := div_nonneg (mul_nonneg hl.le hq) hX.le
    have hSX : l * S = X - X⁻¹ := by
      change l * profileCapillarySlope scale t q = _
      rw [profileCapillarySlope_eq_root_difference scale t hq]
      change l * ((X - X⁻¹) / l) = _
      field_simp
    have hcS : c * l ≤ delta * capillarity / 2 := calc
      _ ≤ (delta * capillarity / (2 * Real.exp 1)) * Real.exp 1 :=
        mul_le_mul (min_le_right _ _) hl1 hl.le (by positivity)
      _ = _ := by field_simp
    have hCX : c * X ≤ ρ + delta * capillarity * S / 2 := by
      have hinv : X⁻¹ ≤ 1 := (inv_le_one₀ hX).mpr hX1
      have hsum : X ≤ 1 + l * S := by linarith only [hSX, hinv]
      nlinarith only [mul_le_mul_of_nonneg_left hsum hc.le, mul_le_mul_of_nonneg_right hcS hS,
        (min_le_left r (delta * capillarity / (2 * Real.exp 1))).trans hρ]
    have htotal : c * X ≤ delta * Q + ρ + delta * capillarity * S / 2 := by
      linarith only [hCX, mul_nonneg hdelta.le hQ]
    have hbound : G * (c * b * b) ≤ u * (delta * Q + ρ + delta * capillarity * S / 2) := calc
      _ = (b * G) * (c * b) := by ring
      _ ≤ (Real.exp (2 * j.1) * X) * (c * b) := mul_le_mul_of_nonneg_right hG (by positivity)
      _ ≤ ((Real.exp (2 * t) * X) * X) * (c * b) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE hX.le) (by positivity)
      _ = b * (Real.exp (2 * t) * X * (c * X)) := by ring
      _ ≤ l * (Real.exp (2 * t) * X * (c * X)) := mul_le_mul_of_nonneg_right hbl (by positivity)
      _ = u * (c * X) := by rw [hu]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htotal (by rw [hu]; positivity)
    have hdiv := (le_div_iff₀ (show 0 < c * b * b by positivity)).mpr hbound
    rw [highValueTail, ite_eq_left hhigh]
    change G ≤ A + (1 / (c * b * b)) * (u * (delta * Q + ρ + delta * capillarity * S / 2))
    rw [one_div, ← div_eq_inv_mul]
    linarith only [hdiv, hA]
  · have hz : j.1 ≤ M + 1 := (lt_of_not_ge hhigh).le
    have hlower : b * G ≤ L := hG.trans (by
      rw [hex, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by dsimp only [t]; linarith only [hfloor, hz]))
    rw [highValueTail, ite_eq_right hhigh, mul_zero, add_zero]
    change G ≤ L / b
    exact (le_div_iff₀ hb).mpr (by rwa [mul_comm G b])

/-- Starting squared-exponential integral for the graph iteration. Only
the patch needs a positive lower bound on the source and finite base volume.
The cutoff and constants precede the choice of patch, solution and measure. -/
theorem exists_active_patch_graph_integral_bound
    (scale delta capillarity epsilon size penaltyBound r : ℝ) (hscale : 0 < scale)
    (hdelta : 0 < delta) (hcap : 0 < capillarity) (hr : 0 < r)
    (penalty : ℝ → ℝ) (hpen : ∀ a, 0 ≤ penalty a ∧ penalty a ≤ 1)
    (hoff : ∀ a, 1 ≤ a → penalty a = 0) {X : Type*} [MeasurableSpace X] :
    ∃ M > (0 : ℝ), ∃ A > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ (μ : Measure X)
      (K : X → CovariantTensor) (j : X → Input) (s : ℝ) (ρ P₀ P₁ : X → ℝ)
      (patch : Set X), MeasurableSet patch → μ patch < ⊤ → s ∈ Icc 0 1 →
      (∀ᵐ x ∂μ, -epsilon ≤ height 1 scale hscale (j x) ∧
        (∀ i ≠ (0 : SpatialIndex), (j x).2.2.1 i = 0) ∧
        (∀ i k, K x i k = K x k i) ∧ (∀ i k, (j x).2.2.2 i k = (j x).2.2.2 k i) ∧
        0 ≤ ρ x ∧ size * (P₀ x + (1 - (denominator 1 scale hscale (j x))⁻¹) * P₁ x)
          ∈ Icc 0 penaltyBound) → (∀ᵐ x ∂μ.restrict patch, r ≤ ρ x) →
      let tail := fun x => highValueTail M scale hscale delta capillarity (ρ x) (K x) (j x)
      let work := fun x => scalarCutoffWork M scale hscale s delta capillarity epsilon size
        (ρ x) (P₀ x) (P₁ x) penalty (K x) (j x)
      let graph := fun x => graphExponentialDensity (j x)
      AEStronglyMeasurable tail μ → Integrable work μ →
      Integrable (fun x => tensorNormSq 1 (K x)) μ → (∫ x, work x ∂μ) = 0 →
      AEStronglyMeasurable graph (μ.restrict patch) →
      Integrable graph (μ.restrict patch) ∧ (∫ x in patch, graph x ∂μ) ≤
        A * (μ patch).toReal + B * ∫ x, tensorNormSq 1 (K x) ∂μ := by
  obtain ⟨M, hM, C, hC, htailBound⟩ := exists_active_drift_tail_estimate scale delta capillarity
    epsilon size penaltyBound hscale hdelta hcap penalty hpen hoff
  obtain ⟨A, hA, b, hb, hgraphBound⟩ :=
    exists_graph_density_bound M scale delta capillarity epsilon r hscale hdelta hcap hr
  refine ⟨M, hM, A, hA, b * C, mul_nonneg hb.le hC, ?_⟩
  intro μ K j s ρ P₀ P₁ patch hpatch hfinite hs hgeom hρ tail work graph htail hwork htensor hzero hgraph
  let : IsFiniteMeasure (μ.restrict patch) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hpt : ∀ᵐ x ∂μ, 0 ≤ tail x ∧ tail x ≤ work x + C * tensorNormSq 1 (K x) := by
    filter_upwards [hgeom] with x hx
    obtain ⟨hf, ha, hK, hH, hpos, hcharge⟩ := hx
    exact htailBound (K x) (j x) s (ρ x) (P₀ x) (P₁ x) hs hf ha hK hH hpos hcharge
  obtain ⟨hi, hbound⟩ := integral_highValueTail_le μ tail work _ C htail hwork htensor hpt hzero
  have hmajor : Integrable (fun x => A + b * tail x) (μ.restrict patch) :=
    (integrable_const A).add (hi.integrableOn.const_mul b)
  have hpatchGeom := ae_restrict_of_ae hgeom (s := patch)
  have hcompare : ∀ᵐ x ∂μ.restrict patch, graph x ≤ A + b * tail x := by
    filter_upwards [hρ, hpatchGeom] with x hx hx'
    obtain ⟨hf, ha, hK, hH, _, _⟩ := hx'
    apply hgraphBound (j x) (K x) (ρ x) hf hx
    apply le_trans _ (orthonormal_axial_quadratic_controls_height (K x) scale hscale (j x) ha hK hH)
    have hd := inv_pos.mpr (denominator_pos 1 scale hscale (j x))
    positivity
  have hI : Integrable graph (μ.restrict patch) := hmajor.mono' hgraph (hcompare.mono fun x hx => by
    have hp : 0 ≤ graph x := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hp] using hx)
  have hall : (∫ x in patch, tail x ∂μ) ≤ C * ∫ x, tensorNormSq 1 (K x) ∂μ :=
    (setIntegral_le_integral hi (hpt.mono fun x hx => hx.1)).trans hbound
  have hres := integral_mono_ae hI hmajor hcompare
  rw [integral_add (integrable_const A) (hi.integrableOn.const_mul b),
    integral_const, integral_const_mul] at hres
  simp only [measureReal_def, Measure.restrict_apply_univ, smul_eq_mul] at hres
  refine ⟨hI, ?_⟩
  nlinarith only [hres, mul_le_mul_of_nonneg_left hall hb.le]

end JSPPenrose.FixedProfileJet
