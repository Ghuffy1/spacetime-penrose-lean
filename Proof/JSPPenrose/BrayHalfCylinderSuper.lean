import JSPPenrose.BrayHalfCylinderProfile
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold.Cylindrical
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
open SmoothPositivePartApproximation

variable {r t s : ℝ}


def radialLap (v : ℝ → ℝ) (t : ℝ) :=
  deriv (deriv v) t + 2 * deriv v t / t

theorem deriv_nonpositive (hr : 0 < r) (t : ℝ) : deriv (profile r) t ≤ 0 := by
  apply nonpos_of_mul_nonpos_left _ (radius_pos hr t)
  linarith only [first hr t,mul_nonneg (profile_pos hr t).le (slope_bounds r t).1]

theorem lap_nonpositive (hr : 0 < r) (ht : 0 < t) : radialLap (profile r) t ≤ 0 := by
  have hh : 0 ≤ 4*radius r t / t - 3 * deriv (radius r) t := by
    rw [sub_nonneg,le_div_iff₀ ht]
    nlinarith only [ht,radius_ge hr t,(slope_bounds r t).2]
  have hv := mul_nonpos_of_nonpos_of_nonneg (deriv_nonpositive hr t) hh
  have hw := mul_nonneg (profile_pos hr t).le (convex hr t)
  apply nonpos_of_mul_nonpos_left _ (radius_pos hr t)
  unfold radialLap
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [second hr t,hv,hw]

theorem lap_outside (hr : 0 < r) (ht : 4*r < t) :
    radialLap (profile r) t = -profile r t / (4*t^2) := by
  have h : radius r =ᶠ[𝓝 t] id :=
    (eventually_gt_nhds ht).mono fun _ h' => radius_linear hr (le_of_lt h')
  have he : deriv (radius r) =ᶠ[𝓝 t] (fun _ => (1:ℝ)) := by
    filter_upwards [h.deriv] with x hx
    rw [hx,deriv_id]
  have h₁ := first hr t
  have h₂ := second hr t
  rw [h.self_of_nhds,id_eq,he.self_of_nhds] at h₁ h₂
  rw [he.deriv_eq,deriv_const] at h₂
  have ht' : 0 < t := by linarith
  unfold radialLap
  field_simp
  linarith only [h₁,congrArg (fun a => a * (2*t)) h₂]

theorem reserve (hr : 0 < r) (ht : 4*r < t) (ht' : t ≤ 5*r) :
    1 / (1000*r^2) ≤ -profile r t * radialLap (profile r) t := by
  rw [lap_outside hr ht,show -profile r t * (-profile r t / (4*t^2)) =
    profile r t^2 / (4*t^2) by ring]
  have hp : 0 < t := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := profile_lower hr (show t ≤ 25*r by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg r)]

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold.Cylindrical
