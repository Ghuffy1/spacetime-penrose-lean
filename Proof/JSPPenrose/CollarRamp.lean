module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
A concrete smooth increasing collar ramp has uniformly positive derivative
through the first three quarters of its transition and is constant after one.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Interval

def rampWeight (parameter : ℝ) : ℝ :=
  1 - Real.smoothTransition (4 * parameter - 3)

def rampNormalization : ℝ := ∫ parameter in (0 : ℝ)..1, rampWeight parameter

def ramp (parameter : ℝ) : ℝ :=
  rampNormalization⁻¹ * ∫ other in (0 : ℝ)..parameter, rampWeight other

theorem rampWeight_smooth : ContDiff ℝ ∞ rampWeight :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem rampWeight_nonneg (parameter : ℝ) : 0 ≤ rampWeight parameter :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

theorem rampWeight_le_one (parameter : ℝ) : rampWeight parameter ≤ 1 := by
  have h := Real.smoothTransition.nonneg (4 * parameter - 3)
  change 1 - Real.smoothTransition (4 * parameter - 3) ≤ 1
  linarith

theorem rampWeight_eq_one {parameter : ℝ} (hparameter : parameter ≤ 3 / 4) :
    rampWeight parameter = 1 := by
  have h := Real.smoothTransition.zero_of_nonpos (show 4 * parameter - 3 ≤ 0 by linarith)
  simp only [rampWeight, h, sub_zero]

theorem rampWeight_eq_zero {parameter : ℝ} (hparameter : 1 ≤ parameter) :
    rampWeight parameter = 0 := by
  have h := Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * parameter - 3 by linarith)
  simp only [rampWeight, h, sub_self]

theorem rampWeight_integral_early {parameter : ℝ} (hparameter : parameter ≤ 3 / 4) :
    (∫ other in (0 : ℝ)..parameter, rampWeight other) = parameter := by
  calc
    _ = ∫ _other in (0 : ℝ)..parameter, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro other hother
      apply rampWeight_eq_one
      change min (0 : ℝ) parameter ≤ other ∧ other ≤ max (0 : ℝ) parameter at hother
      exact hother.2.trans (max_le (by norm_num) hparameter)
    _ = parameter := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

theorem rampNormalization_bounds : 3 / 4 ≤ rampNormalization ∧ rampNormalization ≤ 1 := by
  have hnonnegative : ∀ᵐ parameter ∂volume.restrict (Ioc (0 : ℝ) 1), 0 ≤ rampWeight parameter :=
    Eventually.of_forall (fun parameter => rampWeight_nonneg parameter)
  have hsub := intervalIntegral.integral_mono_interval (a := (0 : ℝ)) (b := 3 / 4)
    (c := 0) (d := 1) (by norm_num) (by norm_num) (by norm_num)
    hnonnegative (rampWeight_smooth.continuous.intervalIntegrable 0 1)
  rw [rampWeight_integral_early (by norm_num)] at hsub
  have hupper := intervalIntegral.integral_mono (μ := volume)
    (a := (0 : ℝ)) (b := 1) (g := fun _ : ℝ => 1)
    (by norm_num) (rampWeight_smooth.continuous.intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1) (fun parameter => rampWeight_le_one parameter)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hupper
  exact ⟨hsub, hupper⟩

theorem rampNormalization_pos : 0 < rampNormalization :=
  lt_of_lt_of_le (by norm_num) rampNormalization_bounds.1

theorem ramp_hasDerivAt (parameter : ℝ) :
    HasDerivAt ramp (rampNormalization⁻¹ * rampWeight parameter) parameter := by
  have h := rampWeight_smooth.continuous
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 parameter)
    (h.stronglyMeasurableAtFilter volume (𝓝 parameter)) h.continuousAt).const_mul _

theorem ramp_deriv (parameter : ℝ) :
    deriv ramp parameter = rampNormalization⁻¹ * rampWeight parameter :=
  (ramp_hasDerivAt parameter).deriv

theorem ramp_smooth : ContDiff ℝ ∞ ramp := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun parameter => (ramp_hasDerivAt parameter).differentiableAt, ?_⟩
  have hderivative : deriv ramp = fun parameter => rampNormalization⁻¹ * rampWeight parameter :=
    funext ramp_deriv
  rw [hderivative]
  exact contDiff_const.mul rampWeight_smooth

theorem ramp_monotone : Monotone ramp := by
  apply monotone_of_deriv_nonneg (fun parameter => (ramp_hasDerivAt parameter).differentiableAt)
  intro parameter
  rw [ramp_deriv]
  exact mul_nonneg (inv_nonneg.mpr rampNormalization_pos.le) (rampWeight_nonneg parameter)

theorem ramp_zero : ramp 0 = 0 := by
  simp only [ramp, intervalIntegral.integral_same, mul_zero]

theorem ramp_one : ramp 1 = 1 := by
  change rampNormalization⁻¹ * rampNormalization = 1
  exact inv_mul_cancel₀ rampNormalization_pos.ne'

theorem ramp_eq_one {parameter : ℝ} (hparameter : 1 ≤ parameter) : ramp parameter = 1 := by
  have htail : (∫ other in (1 : ℝ)..parameter, rampWeight other) = 0 := by
    calc
      _ = ∫ _other in (1 : ℝ)..parameter, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro other hother
        rw [uIcc_of_le hparameter] at hother
        exact rampWeight_eq_zero hother.1
      _ = 0 := intervalIntegral.integral_zero
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (f := rampWeight) (a := (0 : ℝ)) (b := 1) (c := parameter)
    (rampWeight_smooth.continuous.intervalIntegrable 0 1)
    (rampWeight_smooth.continuous.intervalIntegrable 1 parameter)
  rw [htail, add_zero] at hsplit
  unfold ramp
  rw [← hsplit]
  exact inv_mul_cancel₀ rampNormalization_pos.ne'

theorem ramp_nonneg {parameter : ℝ} (hparameter : 0 ≤ parameter) : 0 ≤ ramp parameter := by
  have h := ramp_monotone hparameter
  rwa [ramp_zero] at h

theorem ramp_le_one {parameter : ℝ} (hparameter : 0 ≤ parameter) : ramp parameter ≤ 1 := by
  rcases le_total parameter 1 with h | h
  · simpa only [ramp_one] using ramp_monotone h
  · rw [ramp_eq_one h]

theorem ramp_half_le {parameter : ℝ} (hparameter : 1 / 2 ≤ parameter) : 1 / 2 ≤ ramp parameter := by
  have hhalf : 1 / 2 ≤ ramp (1 / 2) := by
    rw [ramp, rampWeight_integral_early (by norm_num)]
    have hnormalization := rampNormalization_bounds.2
    have h := (le_div_iff₀ rampNormalization_pos).mpr
      (show (1 / 2 : ℝ) * rampNormalization ≤ 1 / 2 by nlinarith only [hnormalization])
    simpa only [div_eq_mul_inv, mul_comm] using h
  exact hhalf.trans (ramp_monotone hparameter)

theorem ramp_deriv_ge_one {parameter : ℝ} (hparameter : parameter ≤ 3 / 4) :
    1 ≤ deriv ramp parameter := by
  rw [ramp_deriv, rampWeight_eq_one hparameter, mul_one]
  have h := (le_div_iff₀ rampNormalization_pos).mpr
    (show (1 : ℝ) * rampNormalization ≤ 1 by simpa only [one_mul] using rampNormalization_bounds.2)
  simpa only [one_div] using h

end

end JSPPenrose.CollarConstraint
