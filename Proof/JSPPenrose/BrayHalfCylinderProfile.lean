import JSPPenrose.BrayHalfRoundRadius
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold.Cylindrical
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
open SmoothPositivePartApproximation

variable {r t s : ℝ}


def profile (r t : ℝ) := Real.sqrt (radius r 0 / radius r t)

theorem profile_pos (hr : 0 < r) (t : ℝ) : 0 < profile r t :=
  Real.sqrt_pos.mpr (div_pos (radius_pos hr _) (radius_pos hr _))

theorem profile_smooth (hr : 0 < r) : ContDiff ℝ ∞ (profile r) :=
  ((contDiff_const (c:=radius r 0)).div (radius_smooth r) (fun t => (radius_pos hr t).ne')).sqrt
    (fun t => (div_pos (radius_pos hr _) (radius_pos hr t)).ne')

theorem profile_sq (hr : 0 < r) (t : ℝ) : profile r t ^ 2 = radius r 0 / radius r t :=
  Real.sq_sqrt (div_pos (radius_pos hr _) (radius_pos hr _)).le

theorem profile_fourth (hr : 0 < r) (ht : 4*r ≤ t) :
    profile r t ^ 4 = (radius r 0)^2/t^2 := by
  rw [show (4 : ℕ) = 2*2 by rfl,pow_mul,profile_sq hr,radius_linear hr ht,div_pow]

theorem profile_lower (hr : 0 < r) (ht : t ≤ 25*r) : 1/10 ≤ profile r t ^ 2 := by
  rw [profile_sq hr,le_div_iff₀ (radius_pos hr t)]
  have hh := (radius_upper hr t).trans (max_le ht (by linarith))
  linarith only [hh,radius_lower hr 0,hr]

theorem profile_one (hr : 0 < r) (ht : t < 3*r) : profile r t = 1 := by
  rw [profile,radius_flat hr ht,div_self (radius_pos hr _).ne',Real.sqrt_one]

theorem first (hr : 0 < r) (t : ℝ) :
    2 * deriv (profile r) t * radius r t + profile r t * deriv (radius r) t = 0 := by
  have hv := ((profile_smooth hr).differentiable (by simp) t).hasDerivAt
  have hw := ((radius_smooth r).differentiable (by simp) t).hasDerivAt
  have hh := ((hv.mul hv).mul hw).deriv
  have he : profile r * profile r * radius r = fun _ => radius r 0 := by
    ext x
    change profile r x * profile r x * radius r x = _
    rw [← sq,profile_sq hr,div_mul_cancel₀ _ (radius_pos hr _).ne']
  rw [he,deriv_const,Pi.mul_apply] at hh
  apply (mul_eq_zero.mp (show profile r t *
    (2 * deriv (profile r) t * radius r t + profile r t * deriv (radius r) t) = 0 by
      linarith only [hh])).resolve_left (profile_pos hr t).ne'

theorem second (hr : 0 < r) (t : ℝ) :
    2 * deriv (deriv (profile r)) t * radius r t +
      3 * deriv (profile r) t * deriv (radius r) t +
      profile r t * deriv (deriv (radius r)) t = 0 := by
  have hv := ((profile_smooth hr).differentiable (by simp) t).hasDerivAt
  have hw := ((radius_smooth r).differentiable (by simp) t).hasDerivAt
  have hv' := ((contDiff_infty_iff_deriv.mp (profile_smooth hr)).2.differentiable
    (by simp) t).hasDerivAt
  have hw' := ((contDiff_infty_iff_deriv.mp (radius_smooth r)).2.differentiable
    (by simp) t).hasDerivAt
  have hh := (((hv'.const_mul (2:ℝ)).mul hw).add (hv.mul hw')).deriv
  have he : (fun x => (2:ℝ)*deriv (profile r) x) * radius r + profile r * deriv (radius r) =
      fun _ => (0:ℝ) := funext (first hr)
  rw [he,deriv_const] at hh
  linarith only [hh]

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold.Cylindrical
