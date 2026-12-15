module

public import JSPPenrose.CollarRamp

/-!
A smooth concave cutoff for the Gaussian metric interpolation. Its derivative
is one below one half, zero above one, and strictly decreasing in between.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

def gaussianCutoffBump (time : ℝ) : ℝ :=
  expNegInvGlue (time - 1 / 2) * expNegInvGlue (1 - time)

def gaussianCutoffNormalization : ℝ :=
  ∫ time in (1 / 2 : ℝ)..1, gaussianCutoffBump time

def gaussianCutoffWeight (time : ℝ) : ℝ :=
  1 - gaussianCutoffNormalization⁻¹ *
    ∫ other in (1 / 2 : ℝ)..time, gaussianCutoffBump other

def gaussianSmoothingCutoff (time : ℝ) : ℝ :=
  1 / 2 + ∫ other in (1 / 2 : ℝ)..time, gaussianCutoffWeight other

theorem gaussianCutoffBump_smooth : ContDiff ℝ ∞ gaussianCutoffBump :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem gaussianCutoffBump_nonneg (time : ℝ) : 0 ≤ gaussianCutoffBump time :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem gaussianCutoffBump_pos {time : ℝ} (hleft : 1 / 2 < time) (hright : time < 1) :
    0 < gaussianCutoffBump time :=
  mul_pos (expNegInvGlue.pos_of_pos (by linarith only [hleft]))
    (expNegInvGlue.pos_of_pos (by linarith only [hright]))

theorem gaussianCutoffBump_eq_zero {time : ℝ} (htime : time ≤ 1 / 2 ∨ 1 ≤ time) :
    gaussianCutoffBump time = 0 := by
  rcases htime with hleft | hright
  · simp only [gaussianCutoffBump,
      expNegInvGlue.zero_of_nonpos (show time - 1 / 2 ≤ 0 by linarith), zero_mul]
  · simp only [gaussianCutoffBump,
      expNegInvGlue.zero_of_nonpos (show 1 - time ≤ 0 by linarith), mul_zero]

theorem gaussianCutoffNormalization_pos : 0 < gaussianCutoffNormalization := by
  apply intervalIntegral.integral_pos (by norm_num)
    gaussianCutoffBump_smooth.continuous.continuousOn
    (fun time _ => gaussianCutoffBump_nonneg time)
  exact ⟨3 / 4, by norm_num, gaussianCutoffBump_pos (by norm_num) (by norm_num)⟩

theorem gaussianCutoffWeight_hasDerivAt (time : ℝ) :
    HasDerivAt gaussianCutoffWeight
      (-(gaussianCutoffNormalization⁻¹ * gaussianCutoffBump time)) time := by
  have hcontinuous := gaussianCutoffBump_smooth.continuous
  have hintegral := intervalIntegral.integral_hasDerivAt_right
    (hcontinuous.intervalIntegrable (1 / 2) time)
    (hcontinuous.stronglyMeasurableAtFilter volume (𝓝 time)) hcontinuous.continuousAt
  simpa +instances only [gaussianCutoffWeight, Pi.sub_apply, zero_sub] using!
    (hasDerivAt_const time (1 : ℝ)).sub (hintegral.const_mul gaussianCutoffNormalization⁻¹)

theorem gaussianCutoffWeight_deriv (time : ℝ) :
    deriv gaussianCutoffWeight time =
      -(gaussianCutoffNormalization⁻¹ * gaussianCutoffBump time) :=
  (gaussianCutoffWeight_hasDerivAt time).deriv

theorem gaussianCutoffWeight_smooth : ContDiff ℝ ∞ gaussianCutoffWeight := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun time => (gaussianCutoffWeight_hasDerivAt time).differentiableAt, ?_⟩
  rw [show deriv gaussianCutoffWeight =
    (fun time => -(gaussianCutoffNormalization⁻¹ * gaussianCutoffBump time))
    from funext gaussianCutoffWeight_deriv]
  exact (contDiff_const.mul gaussianCutoffBump_smooth).neg

theorem gaussianCutoffWeight_eq_one {time : ℝ} (htime : time ≤ 1 / 2) :
    gaussianCutoffWeight time = 1 := by
  have hintegral : (∫ other in (1 / 2 : ℝ)..time, gaussianCutoffBump other) = 0 := by
    calc
      _ = ∫ _other in (1 / 2 : ℝ)..time, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro other hother
        rw [uIcc_of_ge htime] at hother
        exact gaussianCutoffBump_eq_zero (Or.inl hother.2)
      _ = 0 := intervalIntegral.integral_zero
  simp only [gaussianCutoffWeight, hintegral, mul_zero, sub_zero]

theorem gaussianCutoffWeight_eq_zero {time : ℝ} (htime : 1 ≤ time) :
    gaussianCutoffWeight time = 0 := by
  have htail : (∫ other in (1 : ℝ)..time, gaussianCutoffBump other) = 0 := by
    calc
      _ = ∫ _other in (1 : ℝ)..time, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro other hother
        rw [uIcc_of_le htime] at hother
        exact gaussianCutoffBump_eq_zero (Or.inr hother.1)
      _ = 0 := intervalIntegral.integral_zero
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (gaussianCutoffBump_smooth.continuous.intervalIntegrable (1 / 2) 1)
    (gaussianCutoffBump_smooth.continuous.intervalIntegrable 1 time)
  rw [htail, add_zero] at hsplit
  change 1 - gaussianCutoffNormalization⁻¹ *
    (∫ other in (1 / 2 : ℝ)..time, gaussianCutoffBump other) = 0
  rw [← hsplit]
  change 1 - gaussianCutoffNormalization⁻¹ * gaussianCutoffNormalization = 0
  rw [inv_mul_cancel₀ gaussianCutoffNormalization_pos.ne', sub_self]

theorem gaussianCutoffWeight_antitone : Antitone gaussianCutoffWeight := by
  apply antitone_of_deriv_nonpos
    (fun time => (gaussianCutoffWeight_hasDerivAt time).differentiableAt)
  intro time
  rw [gaussianCutoffWeight_deriv]
  exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr gaussianCutoffNormalization_pos.le)
    (gaussianCutoffBump_nonneg time))

theorem gaussianCutoffWeight_range (time : ℝ) : gaussianCutoffWeight time ∈ Icc (0 : ℝ) 1 := by
  have hleft := gaussianCutoffWeight_eq_one (time := (1 / 2 : ℝ)) le_rfl
  have hright := gaussianCutoffWeight_eq_zero (time := (1 : ℝ)) le_rfl
  constructor
  · by_cases htime : time ≤ 1
    · simpa only [hright] using gaussianCutoffWeight_antitone htime
    · exact le_of_eq (gaussianCutoffWeight_eq_zero (le_of_not_ge htime)).symm
  · by_cases htime : 1 / 2 ≤ time
    · simpa only [hleft] using gaussianCutoffWeight_antitone htime
    · exact le_of_eq (gaussianCutoffWeight_eq_one (le_of_not_ge htime))

theorem gaussianSmoothingCutoff_hasDerivAt (time : ℝ) :
    HasDerivAt gaussianSmoothingCutoff (gaussianCutoffWeight time) time := by
  have hcontinuous := gaussianCutoffWeight_smooth.continuous
  have hintegral := intervalIntegral.integral_hasDerivAt_right
    (hcontinuous.intervalIntegrable (1 / 2) time)
    (hcontinuous.stronglyMeasurableAtFilter volume (𝓝 time)) hcontinuous.continuousAt
  simpa +instances only [gaussianSmoothingCutoff, Pi.add_apply, zero_add] using!
    (hasDerivAt_const time (1 / 2 : ℝ)).add hintegral

theorem gaussianSmoothingCutoff_deriv (time : ℝ) :
    deriv gaussianSmoothingCutoff time = gaussianCutoffWeight time :=
  (gaussianSmoothingCutoff_hasDerivAt time).deriv

theorem gaussianSmoothingCutoff_smooth : ContDiff ℝ ∞ gaussianSmoothingCutoff := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun time => (gaussianSmoothingCutoff_hasDerivAt time).differentiableAt, ?_⟩
  rw [show deriv gaussianSmoothingCutoff = gaussianCutoffWeight
    from funext gaussianSmoothingCutoff_deriv]
  exact gaussianCutoffWeight_smooth

theorem gaussianSmoothingCutoff_eq_self {time : ℝ} (htime : time ≤ 1 / 2) :
    gaussianSmoothingCutoff time = time := by
  have hintegral : (∫ other in (1 / 2 : ℝ)..time, gaussianCutoffWeight other) = time - 1 / 2 := by
    calc
      _ = ∫ _other in (1 / 2 : ℝ)..time, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro other hother
        rw [uIcc_of_ge htime] at hother
        exact gaussianCutoffWeight_eq_one hother.2
      _ = time - 1 / 2 := by simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  dsimp only [gaussianSmoothingCutoff]
  rw [hintegral]
  ring

theorem gaussianSmoothingCutoff_eq_terminal {time : ℝ} (htime : 1 ≤ time) :
    gaussianSmoothingCutoff time = gaussianSmoothingCutoff 1 := by
  have htail : (∫ other in (1 : ℝ)..time, gaussianCutoffWeight other) = 0 := by
    calc
      _ = ∫ _other in (1 : ℝ)..time, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro other hother
        rw [uIcc_of_le htime] at hother
        exact gaussianCutoffWeight_eq_zero hother.1
      _ = 0 := intervalIntegral.integral_zero
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (gaussianCutoffWeight_smooth.continuous.intervalIntegrable (1 / 2) 1)
    (gaussianCutoffWeight_smooth.continuous.intervalIntegrable 1 time)
  rw [htail, add_zero] at hsplit
  dsimp only [gaussianSmoothingCutoff]
  rw [← hsplit]

theorem gaussianSmoothingCutoff_secondDerivative (time : ℝ) :
    deriv (deriv gaussianSmoothingCutoff) time =
      -(gaussianCutoffNormalization⁻¹ * gaussianCutoffBump time) := by
  rw [show deriv gaussianSmoothingCutoff = gaussianCutoffWeight
    from funext gaussianSmoothingCutoff_deriv, gaussianCutoffWeight_deriv]

theorem gaussianSmoothingCutoff_strict_concavity {time : ℝ}
    (hleft : 1 / 2 < time) (hright : time < 1) :
    deriv (deriv gaussianSmoothingCutoff) time < 0 := by
  rw [gaussianSmoothingCutoff_secondDerivative]
  exact neg_neg_of_pos (mul_pos (inv_pos.mpr gaussianCutoffNormalization_pos)
    (gaussianCutoffBump_pos hleft hright))

theorem gaussianSmoothingCutoff_concavity (time : ℝ) :
    deriv (deriv gaussianSmoothingCutoff) time ≤ 0 := by
  rw [gaussianSmoothingCutoff_secondDerivative]
  exact neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr gaussianCutoffNormalization_pos.le)
    (gaussianCutoffBump_nonneg time))

theorem gaussianSmoothingCutoff_uniform_strict_concavity
    {left right : ℝ} (hleft : 1 / 2 < left) (hright : right < 1) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ time ∈ Icc left right,
      bound ≤ -deriv (deriv gaussianSmoothingCutoff) time := by
  have hcontinuous : Continuous (fun time => -deriv (deriv gaussianSmoothingCutoff) time) := by
    simpa only [show deriv (deriv gaussianSmoothingCutoff) =
      (fun time => -(gaussianCutoffNormalization⁻¹ * gaussianCutoffBump time))
      from funext gaussianSmoothingCutoff_secondDerivative, neg_neg, Pi.mul_apply] using!
      continuous_const.mul gaussianCutoffBump_smooth.continuous
  have hpositive (time : ℝ) (htime : time ∈ Icc left right) :
      0 < -deriv (deriv gaussianSmoothingCutoff) time :=
    neg_pos.mpr (gaussianSmoothingCutoff_strict_concavity
      (hleft.trans_le htime.1) (htime.2.trans_lt hright))
  by_cases hnonempty : (Icc left right).Nonempty
  · obtain ⟨point, hpoint, hminimum⟩ :=
      isCompact_Icc.exists_isMinOn hnonempty hcontinuous.continuousOn
    exact ⟨-deriv (deriv gaussianSmoothingCutoff) point, hpositive point hpoint, hminimum⟩
  · refine ⟨1, zero_lt_one, ?_⟩
    intro time htime
    exact False.elim (hnonempty ⟨time, htime⟩)

theorem gaussianSmoothingCutoff_monotone : Monotone gaussianSmoothingCutoff := by
  apply monotone_of_deriv_nonneg
    (fun time => (gaussianSmoothingCutoff_hasDerivAt time).differentiableAt)
  intro time
  rw [gaussianSmoothingCutoff_deriv]
  exact (gaussianCutoffWeight_range time).1

theorem gaussianSmoothingCutoff_range {time : ℝ} (htime : time ∈ Icc (0 : ℝ) 1) :
    gaussianSmoothingCutoff time ∈ Icc (0 : ℝ) 1 := by
  have hzero : gaussianSmoothingCutoff 0 = 0 := gaussianSmoothingCutoff_eq_self (by norm_num)
  have hintegral := intervalIntegral.integral_mono (μ := volume) (a := (1 / 2 : ℝ)) (b := 1)
    (g := fun _ : ℝ => 1) (by norm_num)
    (gaussianCutoffWeight_smooth.continuous.intervalIntegrable (1 / 2) 1)
    (continuous_const.intervalIntegrable (1 / 2) 1)
    (fun other => (gaussianCutoffWeight_range other).2)
  have hone : gaussianSmoothingCutoff 1 ≤ 1 := by
    dsimp only [gaussianSmoothingCutoff]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hintegral
    linarith only [hintegral]
  exact ⟨by simpa only [hzero] using gaussianSmoothingCutoff_monotone htime.1,
    (gaussianSmoothingCutoff_monotone htime.2).trans hone⟩

theorem gaussianSmoothingCutoff_range_of_nonneg {time : ℝ} (htime : 0 ≤ time) :
    gaussianSmoothingCutoff time ∈ Icc (0 : ℝ) 1 := by
  by_cases hsmall : time ≤ 1
  · exact gaussianSmoothingCutoff_range ⟨htime, hsmall⟩
  · rw [gaussianSmoothingCutoff_eq_terminal (le_of_not_ge hsmall)]
    exact gaussianSmoothingCutoff_range ⟨zero_le_one, le_rfl⟩

theorem gaussianSmoothingCutoff_sub_self_bound {time : ℝ} (htime : time ∈ Icc (0 : ℝ) 1) :
    |gaussianSmoothingCutoff time - time| ≤ 1 := by
  have hvalue := gaussianSmoothingCutoff_range htime
  exact abs_le.mpr ⟨by linarith only [hvalue.1, htime.2], by linarith only [hvalue.2, htime.1]⟩

end

end JSPPenrose.CollarConstraint
