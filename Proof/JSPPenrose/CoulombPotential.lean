import JSPPenrose.BoostParameters
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A smooth potential equal to the Newtonian kernel beyond the cutoff. -/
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


def coulomb (x : E) := (1 - cut x) * ‖x‖⁻¹

theorem coulomb_smooth : ContDiff ℝ ∞ coulomb := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:E) (by norm_num : (0:ℝ) < 2)] with y hy
    have h : ‖y‖ ≤ 2 := by simpa using (mem_ball.mp hy).le
    simp [coulomb,cut_inner h]
  exact (contDiffAt_const.sub cut.smooth.contDiffAt).mul
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx))

theorem coulomb_value {x : E} (hx : 3 ≤ ‖x‖) : coulomb x = ‖x‖⁻¹ := by
  simp [coulomb,cut_outer hx]

theorem radius_diff {x : E} (hx : 0 < ‖x‖) :
    HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (sq_pos_of_pos hx).ne'
  simp only [Real.sqrt_sq (norm_nonneg _),← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_ofNat,smul_smul] at h
  rwa [show 1 / (2 * ‖x‖) * 2 = ‖x‖⁻¹ by field_simp] at h

theorem coulomb_diff {x : E} (hx : 3 < ‖x‖) :
    HasFDerivAt coulomb ((-(‖x‖⁻¹ ^ 3)) • innerSL ℝ x) x := by
  have hp : 0 < ‖x‖ := by linarith
  have ht := (hasDerivAt_inv hp.ne').comp_hasFDerivAt x (radius_diff hp)
  have he : coulomb =ᶠ[𝓝 x] fun y : E => ‖y‖⁻¹ := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact coulomb_value (le_of_lt hy)
  apply HasFDerivAt.congr_of_eventuallyEq _ he
  convert ht using 1
  · rfl
  rw [smul_smul]
  congr 1
  field_simp

end JSPPenrose.RestCorrection
