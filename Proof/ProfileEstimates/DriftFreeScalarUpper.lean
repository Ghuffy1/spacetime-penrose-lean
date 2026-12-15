module

public import ProfileEstimates.CanonicalQuadraticCoercivity
public import ProfileEstimates.FiniteJetScalarCutoff
public import WeakPenrose.UniformHeightAbsorption

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open CoupledWarp ClosedFloorEstimates Filter Matrix MeasureTheory Set
open scoped ContDiff Topology

theorem orthonormal_axial_weighted_principal_pairing
    (scale : ℝ) (hscale : 0 < scale) (jet : Input)
    (haxis : ∀ i ≠ (0 : SpatialIndex), jet.2.2.1 i = 0) (X : CartesianPoint) :
    let d := (denominator 1 scale hscale jet)⁻¹
    let p := profileSlope scale (height 1 scale hscale jet)
    tensorPairing (weightedTensor 1 1 scale hscale jet) X X =
      4 * conformalWeight 1 scale hscale jet *
        (axialWeight p d * X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) := by
  let p := profileSlope scale (height 1 scale hscale jet)
  let d := (denominator 1 scale hscale jet)⁻¹
  let f₀ := jet.2.2.1 0
  have hw : slopeVector 1 scale hscale jet 0 = fluxWeight 1 scale hscale jet * f₀ := by
    simp [slopeVector, gradient, f₀]
  have hc : correction 1 scale hscale jet * f₀ ^ 2 = 1 - axialWeight p d := by
    have h := orthonormal_axial_projection scale hscale jet haxis
    dsimp only at h
    rw [hw, mul_pow] at h
    unfold correction
    rwa [mul_assoc]
  have haxis1 := haxis 1 (by decide)
  have haxis2 := haxis 2 (by decide)
  have hnormal : 1 - correction 1 scale hscale jet * (jet.2.2.1 0 * jet.2.2.1 0) =
      axialWeight p d := by
    rw [← pow_two]
    change 1 - correction 1 scale hscale jet * f₀ ^ 2 = _
    linarith only [hc]
  unfold weightedTensor tensorPairing
  simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, haxis1, haxis2, zero_mul, mul_zero, sub_zero]
  norm_num [Matrix.one_apply] at *
  rw [hnormal]
  ring

/-- A solution-independent bound for the scalar value on the drift-free path,
including nonzero first profiles. The weak identity is evaluated in orthonormal
slope-aligned frames on the integration domain. -/
theorem uniform_drift_free_scalar_upper
    (scale delta capillarity epsilon penaltySize penaltyBound : ℝ)
    (hscale : 0 < scale) (hdelta : 0 < delta) (hcapillarity : 0 < capillarity)
    (penalty : ℝ → ℝ) (hpenalty : ∀ a, 0 ≤ penalty a ∧ penalty a ≤ 1)
    (hoff : ∀ a, 1 ≤ a → penalty a = 0)
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] :
    ∃ threshold > (0 : ℝ), ∀ (region : Set X) (_ : IsOpen region)
      (jet : X → Input) (tensor : X → CovariantTensor) (s : ℝ)
      (sourceWeight penaltyZero penaltyOne : X → ℝ), 1 ≤ s → s < 4 →
      ContinuousOn (fun x => (jet x).1) (closure region) →
      (∀ᵐ x ∂μ.restrict region,
        (∀ i ≠ (0 : SpatialIndex), (jet x).2.2.1 i = 0) ∧
        (∀ i j, tensor x i j = tensor x j i) ∧
        (∀ i j, (jet x).2.2.2 i j = (jet x).2.2.2 j i) ∧ 0 < sourceWeight x ∧
        penaltySize * (penaltyZero x + (1 - (denominator 1 scale hscale (jet x))⁻¹) * penaltyOne x)
          ∈ Icc 0 penaltyBound) →
      (let test := fun z => Real.smoothTransition (z - threshold)
       let integrand := fun x =>
         deriv test (jet x).1 * (tensorPairing (weightedTensor 1 1 scale hscale (jet x))
           (jet x).2.1 (jet x).2.1 + (jet x).2.1 ⬝ᵥ vectorLoad 1 (tensor x) scale hscale s (jet x)) +
         test (jet x).1 * scalarLoad 1 (tensor x) scale hscale s delta capillarity epsilon penaltySize
           (sourceWeight x) (penaltyZero x) (penaltyOne x) penalty (jet x)
       Integrable integrand (μ.restrict region) ∧ (∫ x in region, integrand x ∂μ) = 0) →
      ∀ x ∈ closure region, (jet x).1 ≤ threshold := by
  obtain ⟨M, hM, hcut⟩ := exists_high_cutoff_for_scalarLoad scale delta capillarity epsilon penaltySize
    penaltyBound hscale hdelta hcapillarity penalty hpenalty hoff
  refine ⟨M, hM, ?_⟩
  intro region hopen jet K s ρ P₀ P₁ hs hs4 hvalue hdata hweak
  let test := fun z => Real.smoothTransition (z - M)
  let work := fun x => tensorPairing (weightedTensor 1 1 scale hscale (jet x)) (jet x).2.1 (jet x).2.1 +
    (jet x).2.1 ⬝ᵥ vectorLoad 1 (K x) scale hscale s (jet x)
  let load := fun x => scalarLoad 1 (K x) scale hscale s delta capillarity epsilon penaltySize
    (ρ x) (P₀ x) (P₁ x) penalty (jet x)
  let I := fun x => deriv test (jet x).1 * work x + test (jet x).1 * load x
  have hmono : Monotone test := fun _ _ hab => Real.smoothTransition.monotone (sub_le_sub_right hab M)
  have hη : 0 < min 1 (4 - s) := lt_min (by norm_num) (sub_pos.mpr hs4)
  have hnodrift : max (1 - s) 0 = 0 := max_eq_right (sub_nonpos.mpr hs)
  have hpoint : ∀ᵐ x ∂μ.restrict region, 0 ≤ I x ∧ (M < (jet x).1 → 0 < I x) := by
    filter_upwards [hdata] with x hx
    obtain ⟨haxis, hK, hH, hρ, hcharge⟩ := hx
    let j := jet x
    let d := (denominator 1 scale hscale j)⁻¹
    let p := profileSlope scale (height 1 scale hscale j)
    have hd : 0 < d := inv_pos.mpr (denominator_pos 1 scale hscale j)
    have hsl := orthonormal_axial_slope_square scale hscale j haxis
    have hd1 : d ≤ 1 := by dsimp only [d]; linarith only [hsl, sq_nonneg (slopeVector 1 scale hscale j 0)]
    have hχ : 0 < axialWeight p d := axialWeight_pos (profileSlope_bounds hscale.le _).1 hd hd1
    have hu : 0 < conformalWeight 1 scale hscale j := by
      rw [conformalWeight_eq_prescribed_exponential]
      exact mul_pos (profileLapse_pos _ _) (Real.exp_pos _)
    have hw : 0 ≤ work x := by
      change 0 ≤ tensorPairing (weightedTensor 1 1 scale hscale j) j.2.1 j.2.1 +
        j.2.1 ⬝ᵥ vectorLoad 1 (K x) scale hscale s j
      rw [orthonormal_axial_weighted_principal_pairing scale hscale j haxis, vectorLoad,
        hnodrift, zero_mul, zero_smul, dotProduct_zero, add_zero]
      change 0 ≤ 4 * conformalWeight 1 scale hscale j *
        (axialWeight p d * j.2.1 0 ^ 2 + j.2.1 1 ^ 2 + j.2.1 2 ^ 2)
      positivity
    have hwork := mul_nonneg (hmono.deriv_nonneg (x := j.1)) hw
    change 0 ≤ deriv test j.1 * work x at hwork
    by_cases hhigh : M < j.1
    · have hQ : 0 ≤ quadratic 1 (K x) scale hscale j := by
        apply le_trans _ (orthonormal_axial_quadratic_controls_height (K x) scale hscale j haxis hK hH)
        change 0 ≤ 2 * (d * _ ^ 2 + _ ^ 2 + _ ^ 2)
        positivity
      have hcap : 0 ≤ profileCapillarySlope scale (height 1 scale hscale j) (slopeNormSq 1 j) :=
        div_nonneg (mul_nonneg (profileLapse_pos _ _).le (le_max_left _ _)) (Real.sqrt_nonneg _)
      have hpositive : 0 < load x := lt_of_lt_of_le (mul_pos (mul_pos hη hu)
        (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (mul_nonneg hdelta.le hQ) hρ)
          (div_nonneg (mul_nonneg (mul_pos hdelta hcapillarity).le hcap) (by norm_num))))
        (hcut 1 (K x) j s (ρ x) (P₀ x) (P₁ x) hs4.le hhigh.le hcharge.1 hcharge.2)
      have hI : 0 < I x := add_pos_of_nonneg_of_pos hwork
        (mul_pos (Real.smoothTransition.pos_of_pos (sub_pos.mpr hhigh)) hpositive)
      exact ⟨hI.le, fun _ => hI⟩
    · have hzero : test j.1 = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt hhigh))
      constructor
      · change 0 ≤ deriv test j.1 * work x + test j.1 * load x
        rwa [hzero, zero_mul, add_zero]
      · exact fun h => (hhigh h).elim
  obtain ⟨hInt, hzero⟩ := hweak
  have hae : I =ᵐ[μ.restrict region] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hpoint.mono fun x hx => hx.1) hInt).mp hzero
  apply continuous_le_on_closure_of_ae_le (measure := μ) hopen le_rfl hvalue
  filter_upwards [hpoint, hae] with x hx hz
  exact le_of_not_gt fun h => (hx.2 h).ne' hz

end JSPPenrose.FixedProfileJet
