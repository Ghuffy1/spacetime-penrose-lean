module

public import ProfileEstimates.PowerTest

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Matrix CoupledWarp ClosedFloorEstimates Set MeasureTheory
open scoped ENNReal NNReal

/-- Squared differential norm for the inverse of the induced product graph metric. -/
def ordinaryGraphGradientSq (j : Input) (X : CartesianPoint) : ℝ :=
  tensorPairing (1 + vecMulVec j.2.2.1 j.2.2.1 : CovariantTensor)⁻¹ X X

theorem ordinary_graph_gradient_axial (j : Input) (ha : ∀ i ≠ (0 : SpatialIndex), j.2.2.1 i = 0)
    (X : CartesianPoint) : ordinaryGraphGradientSq j X = axialPair (1 + slopeNormSq 1 j)⁻¹ X X := by
  let v := j.2.2.1
  let q := slopeNormSq 1 j
  let d₀ := (1 + q)⁻¹
  let A : CovariantTensor := diagonal (fun i => if i = 0 then d₀ else 1)
  have hq : q = (v 0)^2 := orthonormal_axial_slopeNormSq j ha
  have hn : 1 + (v 0)^2 ≠ 0 := by positivity
  have hi : (1 + vecMulVec v v : CovariantTensor)⁻¹ = A := by
    apply Matrix.inv_eq_right_inv
    ext i m
    fin_cases i <;> fin_cases m <;>
      simp [A, d₀, hq, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, Matrix.diagonal_apply,
        show v 1 = 0 from ha 1 (by decide), show v 2 = 0 from ha 2 (by decide), ← pow_two, hn]
  unfold ordinaryGraphGradientSq
  rw [hi]
  simp [tensorPairing, axialPair, A, d₀, q, Fin.sum_univ_three, Matrix.diagonal_apply]

/-- Uniform comparison of the two volume weights and the two inverse
metrics. The constants depend only on scale and the closed height floor. -/
theorem exists_graph_axial_comparison (scale floor : ℝ) (hs : 0 < scale) :
    ∃ b > (0 : ℝ), ∃ A ≥ (1 : ℝ), ∀ j : Input, floor ≤ height 1 scale hs j →
      let q := slopeNormSq 1 j
      let X := Real.sqrt (denominator 1 scale hs j)
      let W := Real.sqrt (1 + q)
      let d := (denominator 1 scale hs j)⁻¹
      let χ := axialWeight (profileSlope scale (height 1 scale hs j)) d
      b * W ≤ X ∧ X ≤ A * W ∧ ∀ V : CartesianPoint, axialPair (1 + q)⁻¹ V V ≤ A * axialPair χ V V := by
  let b := min 1 (profileLapse scale floor)
  let E := 1 + (Real.exp 1)^2
  let A := E * (4 + scale)
  have hb : 0 < b := lt_min (by norm_num) (profileLapse_pos _ _)
  have hE : 1 ≤ E := by dsimp only [E]; linarith only [sq_nonneg (Real.exp 1)]
  have hEA : E ≤ A := by dsimp only [A]; nlinarith only [hE, mul_nonneg (zero_le_one.trans hE) hs.le]
  have hA : 1 ≤ A := hE.trans hEA
  refine ⟨b, hb, A, hA, ?_⟩
  intro j hf q X W d χ
  let l := profileLapse scale (height 1 scale hs j)
  let p := profileSlope scale (height 1 scale hs j)
  let D := denominator 1 scale hs j
  let R := 4 + p * (1 - d)
  have hq : 0 ≤ q := le_max_left _ _
  have hW : 0 < 1 + q := by linarith only [hq]
  have hD : 0 < D := denominator_pos _ _ _ _
  have hDeq : D = 1 + l^2 * q := rfl
  have hd : 0 < d := inv_pos.mpr hD
  have hd₁ : d ≤ 1 := inv_le_one_of_one_le₀ (show 1 ≤ D by rw [hDeq]; linarith only [mul_nonneg (sq_nonneg l) hq])
  have hp : 0 ≤ p := (profileSlope_bounds hs.le _).1
  have hR : 0 < R := axialDenominator_pos hp hd₁
  have hRp : R ≤ 4 + scale := by
    dsimp only [R]
    nlinarith only [mul_nonneg hp hd.le, show p ≤ scale from (profileSlope_bounds hs.le _).2]
  have hDupper : D ≤ E * (1 + q) := by
    rw [hDeq]
    have hl := pow_le_pow_left₀ (profileLapse_pos scale (height 1 scale hs j)).le (profileLapse_le_exp_one hs _) 2
    change l^2 ≤ (Real.exp 1)^2 at hl
    dsimp only [E]
    nlinarith only [mul_le_mul_of_nonneg_right hl hq, hq, sq_nonneg (Real.exp 1)]
  have hXsq : X^2 = D := Real.sq_sqrt hD.le
  have hWsq : W^2 = 1 + q := Real.sq_sqrt hW.le
  refine ⟨?_, ?_, ?_⟩
  · apply (sq_le_sq₀ (mul_nonneg hb.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, hXsq, hWsq, hDeq]
    have hb1 : b ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hb.le (min_le_left _ _) 2
    have hbl : b ≤ l := (min_le_right _ _).trans (profileLapse_monotone hs.le hf)
    nlinarith only [hb1, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le hbl 2) hq]
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (zero_le_one.trans hA) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, hXsq, hWsq]
    have hAA : A ≤ A^2 := by nlinarith only [mul_nonneg (zero_le_one.trans hA) (sub_nonneg.mpr hA)]
    exact hDupper.trans (mul_le_mul_of_nonneg_right (hEA.trans hAA) hW.le)
  · have hc : (1 + q)⁻¹ ≤ A * χ := by
      have h₁ : (1 + q)⁻¹ ≤ E * d := by
        change (1 + q)⁻¹ ≤ E * D⁻¹
        rw [← div_eq_mul_inv, le_div_iff₀ hD, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hW]
        exact hDupper
      apply h₁.trans
      change E * d ≤ A * (4 * d / R)
      rw [mul_div_assoc', le_div_iff₀ hR]
      dsimp only [A]
      nlinarith only [mul_le_mul_of_nonneg_left hRp (mul_nonneg (zero_le_one.trans hE) hd.le),
        mul_nonneg (mul_nonneg (zero_le_one.trans hE) hd.le) (show 0 ≤ 4 + scale by linarith)]
    intro V
    dsimp only [axialPair]
    nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (V 0)),
      mul_le_mul_of_nonneg_right hA (add_nonneg (sq_nonneg (V 1)) (sq_nonneg (V 2)))]

/-- Base-volume integrand of the canonical scalar equation evaluated at
the nonlinear test. The derivative factor and scalar source use the same jet. -/
def powerTestWork (scale : ℝ) (hs : 0 < scale) (j : Input) (K : CovariantTensor)
    (s k η : ℝ) (dη : CartesianPoint) (δ τ ε size ρ P₀ P₁ : ℝ) (penalty : ℝ → ℝ) : ℝ :=
  let t := height 1 scale hs j
  let L := Real.exp (2 * t) * profileLapse scale t
  let V := powerTestCovector k η (profileSlope scale t) dη j.2.1 (heightCovector 1 scale hs j)
  Real.exp (2 * k * j.1) / L * (tensorPairing (weightedTensor 1 1 scale hs j) V j.2.1 +
    V ⬝ᵥ vectorLoad 1 K scale hs s j) +
    profilePowerTest scale k η j.1 t * scalarLoad 1 K scale hs s δ τ ε size ρ P₀ P₁ penalty j

theorem powerTestWork_eq (scale : ℝ) (hs : 0 < scale) (j : Input) (K : CovariantTensor)
    (s k η : ℝ) (dη : CartesianPoint) (δ τ ε size ρ P₀ P₁ : ℝ) (penalty : ℝ → ℝ) :
    powerTestWork scale hs j K s k η dη δ τ ε size ρ P₀ P₁ penalty =
      Real.exp (2 * k * j.1) * Real.sqrt (denominator 1 scale hs j) *
      (powerTestFlux scale hs j K s k η dη + η ^ 2 *
        (scalarLoad 1 K scale hs s δ τ ε size ρ P₀ P₁ penalty j / conformalWeight 1 scale hs j)) := by
  unfold powerTestWork powerTestFlux profilePowerTest conformalWeight
  dsimp only
  field_simp [(Real.exp_pos _).ne', (profileLapse_pos _ _).ne',
    (Real.sqrt_pos.mpr (denominator_pos 1 scale hs j)).ne']

/-- Pointwise lower estimate for the full weak work of the exponential
test. The errors use only background bounds and the base cutoff gradient. -/
theorem exists_graph_power_work_bound (scale floor δ τ ε size P N : ℝ) (hs : 0 < scale)
    (hδ : 0 < δ) (hτ : 0 < τ) (hP : 0 ≤ P) (hN : 0 ≤ N) (penalty : ℝ → ℝ)
    (hpen : ∀ t, penalty t ≤ 1) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (K : CovariantTensor) (j : Input) (s k η : ℝ)
      (dη : CartesianPoint) (ρ P₀ P₁ : ℝ),
      s ∈ Icc (0 : ℝ) 1 → 1 ≤ k → 5 * (scale + 2)^2 ≤ k * δ →
      floor ≤ height 1 scale hs j → (∀ i ≠ (0 : SpatialIndex), j.2.2.1 i = 0) →
      (∀ i m, K i m = K m i) → (∀ i m, j.2.2.2 i m = j.2.2.2 m i) →
      tensorNormSq 1 K ≤ N → 0 ≤ ρ → size * (P₀ + (1 - (denominator 1 scale hs j)⁻¹) * P₁) ∈ Icc 0 P →
      let weight := Real.exp (2 * k * j.1) * (ordinaryGraphWeight j : ℝ)
      let energy := η ^ 2 * (quadratic 1 K scale hs j + k * ordinaryGraphGradientSq j j.2.1)
      c * weight * energy ≤ powerTestWork scale hs j K s k η dη δ τ ε size ρ P₀ P₁ penalty +
        C * k * weight * (η ^ 2 + axialPair 1 dη dη) := by
  obtain ⟨b, hb, A, hA, hcomp⟩ := exists_graph_axial_comparison scale floor hs
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  let β := min (δ / 2) (1 / A)
  have hβ : 0 < β := lt_min (by positivity) (by positivity)
  let B := 17 + P + 3 * N
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨b * β, mul_pos hb hβ, A * B, mul_pos hA₀ hB, ?_⟩
  intro K j s k η dη ρ P₀ P₁ hpath hk hlarge hf ha hK hH hTK hρ hcharge weight energy
  let Q := quadratic 1 K scale hs j
  let p := profileSlope scale (height 1 scale hs j)
  let d := (denominator 1 scale hs j)⁻¹
  let χ := axialWeight p d
  let X := Real.sqrt (denominator 1 scale hs j)
  let W := (ordinaryGraphWeight j : ℝ)
  let E := Real.exp (2 * k * j.1)
  let G := ordinaryGraphGradientSq j j.2.1
  let Z := axialPair χ j.2.1 j.2.1
  let g := axialPair 1 dη dη
  let u := conformalWeight 1 scale hs j
  let src := scalarLoad 1 K scale hs s δ τ ε size ρ P₀ P₁ penalty j / u
  let flux := powerTestFlux scale hs j K s k η dη
  have hX : 0 < X := Real.sqrt_pos.mpr (denominator_pos _ _ _ _)
  have hE : 0 < E := Real.exp_pos _
  have hW : 0 ≤ W := (ordinaryGraphWeight j).property
  have hχ : 0 ≤ χ := (axialWeight_pos (profileSlope_bounds hs.le _).1
    (inv_pos.mpr (denominator_pos 1 scale hs j)) (by
      have hl := orthonormal_axial_slope_square scale hs j ha
      change _ ≤ (1 : ℝ)
      linarith only [hl, sq_nonneg (slopeVector 1 scale hs j 0)])).le
  have hZ : 0 ≤ Z := by
    dsimp only [Z, axialPair]; nlinarith only [mul_nonneg hχ (sq_nonneg (j.2.1 0)), sq_nonneg (j.2.1 1), sq_nonneg (j.2.1 2)]
  have hg : 0 ≤ g := by dsimp only [g, axialPair]; nlinarith only [sq_nonneg (dη 0), sq_nonneg (dη 1), sq_nonneg (dη 2)]
  have hQ : 0 ≤ Q := by
    apply le_trans _ (orthonormal_axial_quadratic_controls_height K scale hs j ha hK hH)
    have hpos := inv_pos.mpr (denominator_pos 1 scale hs j)
    positivity
  have hG : 0 ≤ G := by
    dsimp only [G]
    rw [ordinary_graph_gradient_axial j ha]
    have hd₀ : 0 ≤ (1 + slopeNormSq 1 j)⁻¹ := inv_nonneg.mpr (by linarith only [show 0 ≤ slopeNormSq 1 j from le_max_left _ _])
    dsimp only [axialPair]
    nlinarith only [mul_nonneg hd₀ (sq_nonneg (j.2.1 0)), sq_nonneg (j.2.1 1), sq_nonneg (j.2.1 2)]
  obtain ⟨hbW, hXW, hmetrics⟩ := hcomp j hf
  change b * W ≤ X at hbW
  change X ≤ A * W at hXW
  have hGZ : G ≤ A * Z := by
    rw [show G = _ from ordinary_graph_gradient_axial j ha j.2.1]
    exact hmetrics _
  have hsG : β * G ≤ Z := by
    have hcoef := (le_div_iff₀ hA₀).mp (show β ≤ 1 / A from min_le_right _ _)
    nlinarith only [mul_le_mul_of_nonneg_left hGZ hβ.le, mul_le_mul_of_nonneg_right hcoef hZ]
  have hu : 0 < u := mul_pos (mul_pos (Real.exp_pos _) (profileLapse_pos _ _)) hX
  have hsrc : δ * Q - P ≤ src := by
    have hfac : min 1 (4 - s) = 1 := min_eq_left (by linarith only [hpath.2])
    change _ ≤ scalarLoad 1 K scale hs s δ τ ε size ρ P₀ P₁ penalty j / u
    rw [scalarLoad, hfac, one_mul]
    change _ ≤ u * _ / u
    rw [mul_div_cancel_left₀ _ hu.ne']
    let a := penalty (scale * (height 1 scale hs j + ε))
    have hcharge' := mul_le_mul_of_nonneg_right (show a ≤ 1 from hpen _) hcharge.1
    have hpos : 0 ≤ δ * τ * profileLapse scale (height 1 scale hs j) * slopeNormSq 1 j / X :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hδ.le hτ.le) (profileLapse_pos _ _).le)
        (show 0 ≤ slopeNormSq 1 j from le_max_left _ _)) hX.le
    change δ * Q - P ≤ δ * Q + ρ + δ * τ * profileLapse scale (height 1 scale hs j) * slopeNormSq 1 j / X -
      a * size * (P₀ + (1 - (denominator 1 scale hs j)⁻¹) * P₁)
    nlinarith only [hcharge', hcharge.2, hρ, hpos]
  have hk₀ : 0 < k := by linarith only [hk]
  have henergy : 0 ≤ energy := mul_nonneg (sq_nonneg η) (add_nonneg hQ (mul_nonneg hk₀.le hG))
  have hflux := active_power_flux_estimate scale δ hs hδ K j s k η dη hpath hk hlarge ha hK hH
  change 2 * k * η^2 * Z ≤ flux + 17 * g + δ / 2 * η^2 * Q + 3 * k * η^2 * tensorNormSq 1 K at hflux
  have hmain : β * energy ≤ flux + η^2 * src + B * k * (η^2 + g) := by
    dsimp only [energy, B]
    nlinarith only [hflux, mul_le_mul_of_nonneg_right (show β ≤ δ / 2 from min_le_left _ _) (mul_nonneg (sq_nonneg η) hQ),
      mul_le_mul_of_nonneg_right hsG (mul_nonneg (sq_nonneg η) hk₀.le),
      mul_le_mul_of_nonneg_left hsrc (sq_nonneg η), mul_le_mul_of_nonneg_left hTK (by positivity : 0 ≤ 3 * k * η^2),
      mul_nonneg (mul_nonneg hk₀.le (sq_nonneg η)) hZ, mul_nonneg (sub_nonneg.mpr hk) hg,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hk) hP) (sq_nonneg η), mul_nonneg hk₀.le (sq_nonneg η),
      mul_nonneg (mul_nonneg hP hk₀.le) hg, mul_nonneg (mul_nonneg hN hk₀.le) hg]
  rw [powerTestWork_eq]
  change b * β * (E * W) * energy ≤ E * X * (flux + η^2 * src) + A * B * k * (E * W) * (η^2 + g)
  nlinarith only [mul_le_mul_of_nonneg_left hmain (mul_nonneg hE.le hX.le),
    mul_le_mul_of_nonneg_right hbW (mul_nonneg (mul_nonneg hβ.le hE.le) henergy),
    mul_le_mul_of_nonneg_right hXW (mul_nonneg (mul_nonneg (mul_nonneg hB.le hk₀.le) hE.le)
      (add_nonneg (sq_nonneg η) hg))]

end JSPPenrose.FixedProfileJet

