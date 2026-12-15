module

public import JSPPenrose.CoupledBoundedSource
public import JSPPenrose.CoupledSpatialFlux
public import JSPPenrose.CoupledProfileSlopeBound
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue

/-! Scalar profile coefficients have uniform bounds on the normalized slope range. -/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Set
open scoped ContDiff NNReal RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem normalizedSlope_norm_sq_eq_fraction (lapse : ℝ → ℝ) (hpositive : ∀ height, 0 < lapse height)
    (height : ℝ) (slope : V) :
    ‖normalizedSlope lapse height slope‖ ^ 2 = heightFraction lapse height slope := by
  rw [normalizedSlope, norm_smul, Real.norm_eq_abs,
    abs_of_pos (fluxWeight_pos lapse hpositive height slope), mul_pow, fluxWeight_sq]
  have hdenominator := (heightDenominator_pos lapse height slope).ne'
  dsimp only [heightFraction, heightDenominator] at hdenominator ⊢
  field_simp [hdenominator]
  <;> ring

theorem profileHeight_slope_lipschitz (scale : ℝ) (hscale : 0 < scale) (value : ℝ) :
    LipschitzWith ⟨Real.exp 1 / 4, by positivity⟩
      (fun slope : V => profileHeight scale hscale (value, slope)) := by
  let height : V → ℝ := fun slope => profileHeight scale hscale (value, slope)
  have hderivative (slope : V) : HasFDerivAt height
      ((implicitHeightDerivative (profileLapse scale) (height slope) slope).comp
        (ContinuousLinearMap.inr ℝ ℝ V)) slope := by
    exact (profileHeight_hasFDerivAt scale hscale (value, slope)).comp slope
      (hasFDerivAt_prodMk_right value slope)
  have hweight (slope : V) :
      fluxWeight (profileLapse scale) (height slope) slope ≤ Real.exp 1 :=
    (fluxWeight_le_lapse _ (profileLapse_pos scale) _ _).trans (profileLapse_le_exp_one hscale _)
  have hnormalized (slope : V) : ‖normalizedSlope (profileLapse scale) (height slope) slope‖ ≤ 1 :=
    normalizedSlope_norm_le_one _ (profileLapse_pos scale) _ _
  have hresponse (slope : V) : 4 ≤ heightResponse (profileLapse scale) (height slope) slope := by
    exact le_add_of_nonneg_right (mul_nonneg
      (logarithmicSlope_nonneg _ (profileLapse_pos scale) (profileLapse_monotone hscale.le) _)
      (heightFraction_nonneg _ _ _))
  have hnorm (slope : V) : ‖fderiv ℝ height slope‖ ≤ Real.exp 1 / 4 := by
    rw [(hderivative slope).fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro direction
    have hequal : ((implicitHeightDerivative (profileLapse scale) (height slope) slope).comp
        (ContinuousLinearMap.inr ℝ ℝ V)) direction =
        -(fluxWeight (profileLapse scale) (height slope) slope /
          heightResponse (profileLapse scale) (height slope) slope) *
          inner ℝ (normalizedSlope (profileLapse scale) (height slope) slope) direction := by
      simp only [implicitHeightDerivative, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.inr_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
        mul_zero, zero_sub, normalizedSlope, real_inner_smul_left]
      rw [← fluxWeight_sq]
      ring
    rw [hequal, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (div_nonneg (fluxWeight_pos _ (profileLapse_pos scale) _ _).le
        (heightResponse_pos _ (profileLapse_pos scale) (profileLapse_monotone hscale.le) _ _).le)]
    have hcoefficient : fluxWeight (profileLapse scale) (height slope) slope /
        heightResponse (profileLapse scale) (height slope) slope ≤ Real.exp 1 / 4 :=
      div_le_div₀ (Real.exp_pos 1).le (hweight slope)
        (by norm_num) (hresponse slope)
    calc
      _ ≤ (Real.exp 1 / 4) * (‖normalizedSlope (profileLapse scale) (height slope) slope‖ * ‖direction‖) :=
        mul_le_mul hcoefficient (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (by positivity)
      _ ≤ (Real.exp 1 / 4) * (1 * ‖direction‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hnormalized slope) (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  apply lipschitzWith_of_nnNorm_fderiv_le (fun slope => (hderivative slope).differentiableAt)
  intro slope
  exact_mod_cast hnorm slope

def profileSourceCorrection (pair : ℝ × ℝ) : ℝ := (pair.1 + 4) / (4 + pair.1 * pair.2)

def profileSourceDrift (pair : ℝ × ℝ) : ℝ := 4 * pair.1 * (1 - pair.2) / (4 + pair.1 * pair.2)

theorem exists_profileSource_coefficient_lipschitz (scale : ℝ) (hscale : 0 ≤ scale) :
    ∃ correctionLip driftLip : ℝ≥0,
      LipschitzOnWith correctionLip profileSourceCorrection (Icc (0 : ℝ) scale ×ˢ Icc (0 : ℝ) 1) ∧
      LipschitzOnWith driftLip profileSourceDrift (Icc (0 : ℝ) scale ×ˢ Icc (0 : ℝ) 1) := by
  let region := Icc (0 : ℝ) scale ×ˢ Icc (0 : ℝ) 1
  have hdenominator (point : ℝ × ℝ) (hpoint : point ∈ region) : 4 + point.1 * point.2 ≠ 0 :=
    ne_of_gt (by nlinarith only [hpoint.1.2,mul_nonneg hpoint.1.1 hpoint.2.1])
  have hcorrection : ContDiffOn ℝ 1 profileSourceCorrection region :=
    (contDiffOn_fst.add contDiffOn_const).div
      (contDiffOn_const.add (contDiffOn_fst.mul contDiffOn_snd)) hdenominator
  have hdrift : ContDiffOn ℝ 1 profileSourceDrift region :=
    ((contDiffOn_const.mul contDiffOn_fst).mul (contDiffOn_const.sub contDiffOn_snd)).div
      (contDiffOn_const.add (contDiffOn_fst.mul contDiffOn_snd)) hdenominator
  obtain ⟨correctionLip, hcorrectionLip⟩ := hcorrection.exists_lipschitzOnWith (by norm_num)
    ((convex_Icc 0 scale).prod (convex_Icc 0 1)) (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨driftLip, hdriftLip⟩ := hdrift.exists_lipschitzOnWith (by norm_num)
    ((convex_Icc 0 scale).prod (convex_Icc 0 1)) (isCompact_Icc.prod isCompact_Icc)
  exact ⟨correctionLip, driftLip, hcorrectionLip, hdriftLip⟩

theorem profileSourceCorrection_bounds (scale : ℝ) (hscale : 0 ≤ scale)
    (point : ℝ × ℝ) (hpoint : point ∈ Icc (0 : ℝ) scale ×ˢ Icc (0 : ℝ) 1) :
    0 ≤ profileSourceCorrection point ∧ profileSourceCorrection point ≤ (scale + 4) / 4 := by
  have hdenominator : 4 ≤ 4 + point.1 * point.2 := le_add_of_nonneg_right (mul_nonneg hpoint.1.1 hpoint.2.1)
  constructor
  · exact div_nonneg (by linarith [hpoint.1.1]) (by linarith)
  · exact div_le_div₀ (by linarith) (by linarith [hpoint.1.2]) (by norm_num) hdenominator

theorem profileSourceDrift_bounds (scale : ℝ) (hscale : 0 ≤ scale)
    (point : ℝ × ℝ) (hpoint : point ∈ Icc (0 : ℝ) scale ×ˢ Icc (0 : ℝ) 1) :
    0 ≤ profileSourceDrift point ∧ profileSourceDrift point ≤ scale := by
  have hdenominator : 4 ≤ 4 + point.1 * point.2 := le_add_of_nonneg_right (mul_nonneg hpoint.1.1 hpoint.2.1)
  have hfactor : 0 ≤ 1 - point.2 := sub_nonneg.mpr hpoint.2.2
  have hproduct : 4 * point.1 * (1 - point.2) ≤ 4 * scale := by
    calc
      _ ≤ 4 * point.1 * 1 := mul_le_mul_of_nonneg_left
        (sub_le_self 1 hpoint.2.1) (mul_nonneg (by norm_num) hpoint.1.1)
      _ ≤ 4 * scale := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left hpoint.1.2 (by norm_num)
  constructor
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpoint.1.1) hfactor) (by linarith)
  · calc
      _ ≤ (4 * scale) / 4 := div_le_div₀
        (mul_nonneg (by norm_num) hscale) hproduct (by norm_num) hdenominator
      _ = _ := by ring

theorem exists_profileSource_parameter_lipschitz (scale : ℝ) (hscale : 0 < scale) :
    ∃ constant : ℝ≥0, ∀ (W : Type*) [NormedAddCommGroup W]
      [InnerProductSpace ℝ W] [CompleteSpace W], ∀ value : ℝ,
      LipschitzWith constant (fun slope : W =>
        (profileSlope scale (profileHeight scale hscale (value, slope)),
          ‖profileSpatialFlux scale hscale (fun _ : Unit => value) () slope‖ ^ 2)) := by
  obtain ⟨bound, hbound, hprofileBound⟩ := exists_profileSlope_derivative_bound scale
  let profileLip : ℝ≥0 := ⟨bound, hbound⟩
  have hp : LipschitzWith profileLip (profileSlope scale) := by
    apply lipschitzWith_of_nnNorm_fderiv_le
      ((profileSlope_contDiff scale).differentiable (by simp))
    intro height
    have h : ‖fderiv ℝ (profileSlope scale) height‖ ≤ bound := by
      rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
      exact hprofileBound height
    exact_mod_cast h
  let constant := profileLip * ⟨Real.exp 1 / 4, by positivity⟩ + ⟨2 * Real.exp 1, by positivity⟩
  refine ⟨constant, ?_⟩
  intro W _ _ _ value
  apply LipschitzWith.of_dist_le_mul
  intro first second
  let normalized := profileSpatialFlux (V:=W) scale hscale (fun _ : Unit => value) ()
  have hfirstNorm : ‖normalized first‖ ≤ 1 :=
    normalizedSlope_norm_le_one _ (profileLapse_pos scale) _ _
  have hsecondNorm : ‖normalized second‖ ≤ 1 :=
    normalizedSlope_norm_le_one _ (profileLapse_pos scale) _ _
  have hnormDifference : |‖normalized first‖ - ‖normalized second‖| ≤ Real.exp 1 * ‖first - second‖ :=
    (abs_norm_sub_norm_le _ _).trans
      ((profileSpatialFlux_lipschitz (V:=W) scale hscale (fun _ : Unit => value) ()).norm_sub_le first second)
  have hsquare : |‖normalized first‖ ^ 2 - ‖normalized second‖ ^ 2| ≤
      (2 * Real.exp 1) * ‖first - second‖ := by
    have hequal : ‖normalized first‖ ^ 2 - ‖normalized second‖ ^ 2 =
        (‖normalized first‖ - ‖normalized second‖) * (‖normalized first‖ + ‖normalized second‖) := by ring
    rw [hequal, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hsum : ‖normalized first‖ + ‖normalized second‖ ≤ 2 := by linarith
    exact (mul_le_mul hnormDifference hsum
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans_eq (by ring)
  have hheight := (hp.comp (profileHeight_slope_lipschitz (V := W) scale hscale value)).norm_sub_le first second
  simp only [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  change max |profileSlope scale (profileHeight scale hscale (value, first)) -
      profileSlope scale (profileHeight scale hscale (value, second))|
      |‖normalized first‖ ^ 2 - ‖normalized second‖ ^ 2| ≤ (constant : ℝ) * ‖first - second‖
  apply max_le
  · have h := hheight
    rw [Real.norm_eq_abs] at h
    have hcoefficient : (profileLip : ℝ) * (Real.exp 1 / 4) ≤ (constant : ℝ) := by
      change (profileLip : ℝ) * (Real.exp 1 / 4) ≤
        (profileLip : ℝ) * (Real.exp 1 / 4) + 2 * Real.exp 1
      exact le_add_of_nonneg_right (by positivity)
    exact h.trans (mul_le_mul_of_nonneg_right hcoefficient (norm_nonneg _))
  · have hcoefficient : 2 * Real.exp 1 ≤ (constant : ℝ) := by
      change 2 * Real.exp 1 ≤ (profileLip : ℝ) * (Real.exp 1 / 4) + 2 * Real.exp 1
      exact le_add_of_nonneg_left (by positivity)
    exact hsquare.trans (mul_le_mul_of_nonneg_right hcoefficient (norm_nonneg _))

theorem profileSource_parameters_mem (scale : ℝ) (hscale : 0 < scale) (value : ℝ) (slope : V) :
    (profileSlope scale (profileHeight scale hscale (value, slope)),
      ‖profileSpatialFlux scale hscale (fun _ : Unit => value) () slope‖ ^ 2) ∈
        Icc (0 : ℝ) scale ×ˢ Icc (0 : ℝ) 1 := by
  refine ⟨profileSlope_bounds hscale.le _, sq_nonneg _, ?_⟩
  have hnorm : ‖profileSpatialFlux scale hscale (fun _ : Unit => value) () slope‖ ≤ 1 :=
    normalizedSlope_norm_le_one _ (profileLapse_pos scale) _ _
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by norm_num)

end

end JSPPenrose.CoupledWarp
