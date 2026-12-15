import JSPPenrose.PlaneProfiles

/-! Positivity and regularity in the isotropic Schwarzschild exterior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative


variable (b : Boost)

variable {s : ℝ}

theorem factor_ge (hs : 0 ≤ s) : 1 ≤ staticFactor s :=
  one_le_pow₀ (by linarith)

theorem lapse_pos (hs : 0 ≤ s) (hu : s < 1) : 0 < staticLapse s :=
  div_pos (by linarith) (by linarith)

theorem lapse_le (hs : 0 ≤ s) : staticLapse s ≤ 1 := by
  unfold staticLapse
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem Boost.redshift_ge (hs : 0 ≤ s) (hu : s < 1) : 1 ≤ b.redshift s := by
  have h₁ := factor_ge hs
  have h₂ : staticLapse s ^ 2 / staticFactor s ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [lapse_pos hs hu,lapse_le hs]
  rw [redshift,b.shell]
  linarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖b.p‖)]

theorem lapse_smooth (hs : 0 ≤ s) : ContDiffAt ℝ ∞ staticLapse s :=
  (contDiffAt_const.sub contDiffAt_id).div (contDiffAt_const.add contDiffAt_id)
    (show (1:ℝ) + s ≠ 0 by positivity)

theorem factor_smooth : ContDiff ℝ ∞ staticFactor := by
  unfold staticFactor
  fun_prop

theorem Boost.redshift_smooth (hs : 0 ≤ s) : ContDiffAt ℝ ∞ b.redshift s :=
  contDiffAt_const.sub ((((lapse_smooth hs).pow 2).div factor_smooth.contDiffAt
    (one_pos.trans_le (factor_ge hs)).ne').mul contDiffAt_const)

theorem Boost.normal_smooth (hs : 0 ≤ s) (hu : s < 1) :
    ContDiffAt ℝ ∞ b.normalScale s :=
  (contDiffAt_const.mul (lapse_smooth hs)).div
    ((b.redshift_smooth hs).sqrt (one_pos.trans_le (b.redshift_ge hs hu)).ne')
    (Real.sqrt_pos.mpr (one_pos.trans_le (b.redshift_ge hs hu))).ne'

theorem metricSlope_smooth : ContDiff ℝ ∞ metricSlope := by
  unfold metricSlope
  fun_prop

theorem tiltSlope_smooth (hs : 0 ≤ s) : ContDiffAt ℝ ∞ tiltSlope s :=
  metricSlope_smooth.contDiffAt.add (contDiffAt_const.div
    ((contDiffAt_const.add contDiffAt_id).pow 2) (show (1+s)^2 ≠ 0 by positivity))

theorem Boost.terms_smooth {x : E} (hs : 0 ≤ s) (hu : s < 1) (i j : I) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E => b.planeTerms z.1 z.2 i j) (s,x) := by
  have ha : ContDiffAt ℝ ∞ (fun z : ℝ × E => (1-z.1^2)⁻¹) (s,x) :=
    (contDiffAt_const.sub (contDiffAt_fst.pow 2)).inv (show (1-s^2) ≠ 0 by nlinarith)
  have hb : ContDiffAt ℝ ∞ (fun z : ℝ × E => (1+z.1)⁻¹) (s,x) :=
    (contDiffAt_const.add contDiffAt_fst).inv (show 1+s ≠ 0 by positivity)
  have hc : ContDiffAt ℝ ∞ (fun z : ℝ × E => staticLapse z.1 / (1+z.1)^6) (s,x) :=
    ((lapse_smooth hs).comp (s,x) contDiffAt_fst).div
      ((contDiffAt_const.add contDiffAt_fst).pow 6) (show (1+s)^6 ≠ 0 by positivity)
  exact ((ha.add hb).mul ((contDiffAt_const.mul
    ((b.axis_smooth j).contDiffAt.comp (s,x) contDiffAt_snd)).add
      (contDiffAt_const.mul ((b.axis_smooth i).contDiffAt.comp (s,x) contDiffAt_snd)))).sub
    (((hb.mul contDiffAt_const).add (((hb.add hc).mul contDiffAt_const).mul contDiffAt_const)).mul
      (b.time_smooth.contDiffAt.comp (s,x) contDiffAt_snd))

end JSPPenrose.RestCorrection
