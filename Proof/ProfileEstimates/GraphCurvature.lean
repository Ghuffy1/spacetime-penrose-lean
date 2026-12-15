module

public import ProfileEstimates.PatchGraphEnergy

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Matrix CoupledWarp ClosedFloorEstimates

/-- Two of the nonnegative summands in the canonical square completion.
The axial loss is compensated by the inverse graph denominator. -/
theorem axial_quadratic_controls_traces (K : CovariantTensor) (scale : ℝ) (hs : 0 < scale)
    (j : Input) (ha : ∀ i ≠ (0 : SpatialIndex), j.2.2.1 i = 0)
    (hK : ∀ i k, K i k = K k i) (hH : ∀ i k, j.2.2.2 i k = j.2.2.2 k i) :
    let Q := quadratic 1 K scale hs j
    let N := sumTensor 1 K scale hs j 0 0
    let F := traceValue 1 K scale hs j
    let p := profileSlope scale (height 1 scale hs j)
    let d := (denominator 1 scale hs j)⁻¹
    |F - axialWeight p d / 3 * N| ≤ 2 * Real.sqrt Q ∧ d * |N| ≤ (4 + scale) * Real.sqrt Q := by
  intro Q N F p d
  let v := slopeVector 1 scale hs j 0
  let R := 4 + p * (1 - d)
  let S := sumTensor 1 K scale hs j
  let z := heightCovector 1 scale hs j
  let X := F - axialWeight p d / 3 * N
  have hv : v ^ 2 = 1 - d := orthonormal_axial_slope_square scale hs j ha
  have hd : 0 < d := inv_pos.mpr (denominator_pos 1 scale hs j)
  have hd₁ : d ≤ 1 := by linarith only [hv, sq_nonneg v]
  have hp : 0 ≤ p := (profileSlope_bounds hs.le _).1
  have hp' : p ≤ scale := (profileSlope_bounds hs.le _).2
  have hR : 0 < R := axialDenominator_pos hp hd₁
  have hR' : R ≤ 4 + scale := by dsimp only [R]; nlinarith only [hp', mul_nonneg hp hd.le]
  have he := orthonormal_axial_quadratic_eq_completed_squares K scale hs j ha (sumTensor_symmetric 1 K scale hs j hK hH)
  change Q = transverseTraceFreeSquare S / 2 +
    ((S 0 1 + (p + 1) * v * z 1) ^ 2 + (S 0 2 + (p + 1) * v * z 2) ^ 2) +
    (4 * (p + 1) - v ^ 2) * ((z 1) ^ 2 + (z 2) ^ 2) +
    4 * (p + 1) * d * (z 0 + v * N / R) ^ 2 +
    3 / 4 * X ^ 2 + 4 * d * (9 - d) / (3 * R ^ 2) * N ^ 2 at he
  have hfirst : 0 ≤ transverseTraceFreeSquare S := by unfold transverseTraceFreeSquare; positivity
  have hcoeff : 0 ≤ 4 * (p + 1) - v ^ 2 := by linarith only [hp, hv, hd]
  have hsum : 3 / 4 * X ^ 2 + 4 * d * (9 - d) / (3 * R ^ 2) * N ^ 2 ≤ Q := by
    rw [he]
    linarith only [hfirst, sq_nonneg (S 0 1 + (p + 1) * v * z 1),
      sq_nonneg (S 0 2 + (p + 1) * v * z 2), mul_nonneg hcoeff (add_nonneg (sq_nonneg _) (sq_nonneg _)
        : 0 ≤ (z 1)^2 + (z 2)^2), mul_nonneg (show 0 ≤ 4 * (p+1) * d by positivity) (sq_nonneg (z 0 + v * N / R))]
  have htail : 0 ≤ 4 * d * (9 - d) / (3 * R ^ 2) * N ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg (by positivity) (by linarith only [hd₁])) (by positivity)) (sq_nonneg _)
  have hQ : 0 ≤ Q := (add_nonneg (by positivity) htail).trans hsum
  have hroot := Real.sq_sqrt hQ
  constructor
  · change |X| ≤ 2 * Real.sqrt Q
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    nlinarith only [hsum, htail, hroot, sq_nonneg X]
  · have hfac : d ^ 2 ≤ 4 * d * (9 - d) / 3 := by
      nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hd₁), hd.le]
    have hprod := mul_le_mul_of_nonneg_right hfac (sq_nonneg N)
    have hscaled := mul_le_mul_of_nonneg_right hsum (sq_nonneg R)
    have hcancel : (4 * d * (9 - d) / (3 * R ^ 2) * N ^ 2) * R ^ 2 =
        4 * d * (9 - d) / 3 * N ^ 2 := by field_simp [hR.ne']
    rw [add_mul, hcancel] at hscaled
    apply le_trans _ (mul_le_mul_of_nonneg_right hR' (Real.sqrt_nonneg _))
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, sq_abs, mul_pow, hroot]
    nlinarith only [hprod, hscaled, mul_nonneg (sq_nonneg X) (sq_nonneg R)]

/-- Trace of the ordinary product graph second form in a slope-aligned
orthonormal base frame. -/
def ordinaryGraphMeanCurvature (j : Input) : ℝ :=
  let W := Real.sqrt (1 + slopeNormSq 1 j)
  tensorTrace 1 j.2.2.2 / W - tensorPairing j.2.2.2 j.2.2.1 j.2.2.1 / W ^ 3

theorem ordinaryGraphMeanCurvature_axial (j : Input) (ha : ∀ i ≠ (0 : SpatialIndex), j.2.2.1 i = 0) :
    let q := slopeNormSq 1 j
    ordinaryGraphMeanCurvature j =
      (transverseTrace j.2.2.2 + (1 + q)⁻¹ * j.2.2.2 0 0) / Real.sqrt (1 + q) := by
  intro q
  let W := Real.sqrt (1 + q)
  have hq : 0 ≤ q := le_max_left _ _
  have hW : 0 < W := Real.sqrt_pos.mpr (by linarith only [hq])
  have hsq : W ^ 2 = 1 + q := Real.sq_sqrt (by linarith only [hq])
  have hpair : tensorPairing j.2.2.2 j.2.2.1 j.2.2.1 = j.2.2.2 0 0 * q := by
    rw [show q = _ from orthonormal_axial_slopeNormSq j ha]
    simp [tensorPairing, Fin.sum_univ_three, ha 1 (by decide), ha 2 (by decide), pow_two, mul_assoc]
  unfold ordinaryGraphMeanCurvature
  rw [hpair, tensorTrace_one_axial]
  change (transverseTrace j.2.2.2 + j.2.2.2 0 0) / W - j.2.2.2 0 0 * q / W ^ 3 =
    (transverseTrace j.2.2.2 + (1 + q)⁻¹ * j.2.2.2 0 0) / W
  rw [← hsq]
  have hqeq : q = W ^ 2 - 1 := by linarith only [hsq]
  rw [hqeq]
  field_simp [hW.ne']
  ring

/-- Uniform control of the ordinary graph's mean-curvature trace, with
explicit tensor error. Constants are chosen before the slope or its Hessian. -/
theorem exists_graph_mean_curvature_bound (scale floor : ℝ) (hs : 0 < scale) :
    ∃ C > (0 : ℝ), ∀ (K : CovariantTensor) (j : Input),
      floor ≤ height 1 scale hs j → (∀ i ≠ (0 : SpatialIndex), j.2.2.1 i = 0) →
      (∀ i k, K i k = K k i) → (∀ i k, j.2.2.2 i k = j.2.2.2 k i) →
      |ordinaryGraphMeanCurvature j| ≤ C * (Real.sqrt (quadratic 1 K scale hs j) + Real.sqrt (tensorNormSq 1 K)) := by
  let b := min 1 (profileLapse scale floor)
  let E := 1 + (Real.exp 1) ^ 2
  let A := 2 + (E + 1) * (4 + scale)
  have hb : 0 < b := lt_min (by norm_num) (profileLapse_pos _ _)
  have hE : 0 < E := by dsimp only [E]; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨(A + 3) / b, by positivity, ?_⟩
  intro K j hf ha hK hH
  let q := slopeNormSq 1 j
  let W := Real.sqrt (1 + q)
  let d₀ := (1 + q)⁻¹
  let D := denominator 1 scale hs j
  let d := D⁻¹
  let p := profileSlope scale (height 1 scale hs j)
  let χ := axialWeight p d
  let l := profileLapse scale (height 1 scale hs j)
  let w := fluxWeight 1 scale hs j
  let S := sumTensor 1 K scale hs j
  let N := S 0 0
  let F := traceValue 1 K scale hs j
  let V := Real.sqrt (quadratic 1 K scale hs j)
  let T := Real.sqrt (tensorNormSq 1 K)
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  have hl : 0 < l := profileLapse_pos _ _
  have hbl : b ≤ l := (min_le_right _ _).trans (profileLapse_monotone hs.le hf)
  have hb1 : b ≤ 1 := min_le_left _ _
  have hq : 0 ≤ q := le_max_left _ _
  have hq' : 0 < 1 + q := by linarith only [hq]
  have hW : 0 < W := Real.sqrt_pos.mpr hq'
  have hD : 0 < D := denominator_pos _ _ _ _
  have hroot : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hDeq : D = 1 + l ^ 2 * q := rfl
  have hd : 0 < d := inv_pos.mpr hD
  have hd' : d ≤ 1 := inv_le_one_of_one_le₀ (by rw [hDeq]; linarith only [mul_nonneg (sq_nonneg l) hq])
  have hd₀ : 0 < d₀ := inv_pos.mpr hq'
  have hd₁ : d₀ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hq])
  have hp : 0 ≤ p := (profileSlope_bounds hs.le _).1
  have hχ : 0 < χ := axialWeight_pos hp hd hd'
  have hχd : χ ≤ d := axialWeight_le_self hp hd.le hd'
  have hratio : d₀ ≤ E * d := by
    change (1 + q)⁻¹ ≤ E * D⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ hD, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hq', hDeq]
    have hlE : l ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ hl.le (profileLapse_le_exp_one hs _) 2
    dsimp only [E]
    nlinarith only [mul_le_mul_of_nonneg_right hlE hq, sq_nonneg (Real.exp 1), hq]
  have hbW : b ≤ w * W := by
    change b ≤ l / Real.sqrt D * W
    rw [div_mul_eq_mul_div, le_div_iff₀ hroot]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hD.le, mul_pow, show W ^ 2 = 1 + q from Real.sq_sqrt hq'.le, hDeq]
    have hb₁ : b ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hb.le hb1 2
    have hbl₂ := pow_le_pow_left₀ hb.le hbl 2
    nlinarith only [hbl₂, mul_le_mul_of_nonneg_right hb₁ (mul_nonneg (sq_nonneg l) hq)]
  obtain ⟨hX, hN⟩ := axial_quadratic_controls_traces K scale hs j ha hK hH
  change |F - χ / 3 * N| ≤ 2 * V at hX
  change d * |N| ≤ (4 + scale) * V at hN
  have hF : F = transverseTrace S + χ * N := orthonormal_axial_trace K scale hs j ha
  have hproj : |transverseTrace S + d₀ * N| ≤ A * V := by
    have heq : transverseTrace S + d₀ * N =
        (F - χ / 3 * N) + d₀ * N - (2 * χ / 3) * N := by rw [hF]; ring
    rw [heq]
    calc
      _ ≤ |(F - χ / 3 * N) + d₀ * N| + |(2 * χ / 3) * N| := abs_sub _ _
      _ ≤ (|(F - χ / 3 * N)| + |d₀ * N|) + |(2 * χ / 3) * N| := by gcongr; exact abs_add_le _ _
      _ ≤ A * V := by
        simp only [abs_mul, abs_of_nonneg hd₀.le, abs_of_nonneg (by positivity : 0 ≤ 2 * χ / 3)]
        dsimp only [A]
        nlinarith only [hX, mul_le_mul_of_nonneg_right hratio (abs_nonneg N),
          mul_le_mul_of_nonneg_right (by linarith only [hχd, hχ] : 2 * χ / 3 ≤ d) (abs_nonneg N),
          mul_le_mul_of_nonneg_left hN (show 0 ≤ E + 1 by positivity)]
  have hnorm := tensorNormSq_one K
  have hnorm0 : 0 ≤ tensorNormSq 1 K := by rw [hnorm]; positivity
  have hdiag (i : SpatialIndex) : |K i i| ≤ T := by
    have hi : (K i i) ^ 2 ≤ ∑ k, (K i k) ^ 2 := Finset.single_le_sum (fun k _ => sq_nonneg (K i k)) (Finset.mem_univ i)
    have hrow : ∑ k, (K i k) ^ 2 ≤ ∑ m, ∑ k, (K m k) ^ 2 :=
      Finset.single_le_sum (fun m _ => Finset.sum_nonneg fun k _ => sq_nonneg (K m k)) (Finset.mem_univ i)
    apply (sq_le_sq₀ (abs_nonneg _) hT).mp
    rw [sq_abs, show T ^ 2 = _ from Real.sq_sqrt hnorm0, hnorm]
    exact hi.trans hrow
  have hKT : |transverseTrace K + d₀ * K 0 0| ≤ 3 * T := by
    calc
      _ ≤ |K 1 1 + K 2 2| + |d₀ * K 0 0| := abs_add_le _ _
      _ ≤ 3 * T := by
        rw [abs_mul, abs_of_nonneg hd₀.le]
        linarith only [abs_add_le (K 1 1) (K 2 2), hdiag 0, hdiag 1, hdiag 2,
          mul_le_mul_of_nonneg_right hd₁ (abs_nonneg (K 0 0))]
  have hHid : w * (transverseTrace j.2.2.2 + d₀ * j.2.2.2 0 0) =
      (transverseTrace S + d₀ * N) - (transverseTrace K + d₀ * K 0 0) := by
    dsimp only [S, N, sumTensor, transverseTrace, w, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcurv : (w * W) * |ordinaryGraphMeanCurvature j| ≤ A * V + 3 * T := by
    rw [ordinaryGraphMeanCurvature_axial j ha]
    change w * W * |(transverseTrace j.2.2.2 + d₀ * j.2.2.2 0 0) / W| ≤ _
    rw [abs_div, abs_of_pos hW]
    have hw : 0 < w := div_pos hl hroot
    calc
      _ = |w * (transverseTrace j.2.2.2 + d₀ * j.2.2.2 0 0)| := by rw [abs_mul, abs_of_pos hw]; field_simp
      _ ≤ _ := by rw [hHid]; exact (abs_sub _ _).trans (add_le_add hproj hKT)
  change |ordinaryGraphMeanCurvature j| ≤ (A + 3) / b * (V + T)
  rw [div_mul_eq_mul_div, le_div_iff₀ hb, mul_comm]
  nlinarith only [hcurv, mul_le_mul_of_nonneg_right hbW (abs_nonneg (ordinaryGraphMeanCurvature j)),
    mul_nonneg hA.le hT, hV]

end JSPPenrose.FixedProfileJet

