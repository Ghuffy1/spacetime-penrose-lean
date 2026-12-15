import JSPPenrose.SmoothPositivePartApproximation

/-! A one-dimensional mollified crease with positive acceleration where its
slope has not yet reached one. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Rounding
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {a b c d s t r u : ℝ}

def bump (x : ℝ) := expNegInvGlue (1-x^2)
def mass := ∫ x in (0:ℝ)..1, bump x
def acceleration (x : ℝ) := bump x / mass
def velocity (t : ℝ) := ∫ x in (0:ℝ)..t, acceleration x
def radius (t : ℝ) := 1 + ∫ x in (1:ℝ)..t, velocity x

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

theorem mass_pos : 0 < mass := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (bump_smooth.continuous.intervalIntegrable _ _) _ zero_lt_one
  intro x hx
  exact expNegInvGlue.pos_of_pos (by nlinarith only [hx.1,hx.2])

theorem acc_smooth : ContDiff ℝ ∞ acceleration := bump_smooth.div_const _

theorem acc_pos (h : |t| < 1) : 0 < acceleration t := by
  apply div_pos _ mass_pos
  apply expNegInvGlue.pos_of_pos
  nlinarith only [h,abs_nonneg t,sq_abs t]

theorem acc_nn (t : ℝ) : 0 ≤ acceleration t :=
  div_nonneg (expNegInvGlue.nonneg _) mass_pos.le

theorem acc_zero (h : 1 ≤ |t|) : acceleration t = 0 := by
  rw [acceleration,bump,expNegInvGlue.zero_of_nonpos (by nlinarith only [h,sq_abs t]),zero_div]

theorem acc_even (t : ℝ) : acceleration (-t) = acceleration t := by
  simp [acceleration,bump]

theorem vel_deriv (t : ℝ) : HasDerivAt velocity (acceleration t) t :=
  intervalIntegral.integral_hasDerivAt_right (acc_smooth.continuous.intervalIntegrable _ _)
    (acc_smooth.continuous.stronglyMeasurableAtFilter volume _) acc_smooth.continuous.continuousAt

theorem vel_smooth : ContDiff ℝ ∞ velocity := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (vel_deriv x).differentiableAt,?_⟩
  rw [show deriv velocity = acceleration from funext fun x => (vel_deriv x).deriv]
  exact acc_smooth

theorem vel_odd (t : ℝ) : velocity (-t) = -velocity t := by
  have h := intervalIntegral.integral_comp_neg (f:=acceleration) (a:=0) (b:=t)
  simp only [acc_even,neg_zero] at h
  rw [velocity,velocity,h,intervalIntegral.integral_symm]

theorem vel_late (h : 1 ≤ t) : velocity t = 1 := by
  have hz : (∫ x in (1:ℝ)..t, acceleration x) = 0 := by
    have he : EqOn acceleration (fun _ => (0:ℝ)) (uIcc 1 t) := by
      rw [uIcc_of_le h]
      exact fun x hx => acc_zero (hx.1.trans (le_abs_self _))
    rw [intervalIntegral.integral_congr he]
    simp
  rw [velocity,← intervalIntegral.integral_add_adjacent_intervals
    (acc_smooth.continuous.intervalIntegrable 0 1)
    (acc_smooth.continuous.intervalIntegrable 1 t),hz,add_zero]
  unfold acceleration
  rw [intervalIntegral.integral_div]
  exact div_self mass_pos.ne'

theorem vel_mono : Monotone velocity := by
  intro x y hxy
  rw [velocity,velocity,← intervalIntegral.integral_add_adjacent_intervals
    (acc_smooth.continuous.intervalIntegrable 0 x) (acc_smooth.continuous.intervalIntegrable x y)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall hxy acc_nn)

theorem vel_bounds (h : 0 ≤ t) : velocity t ∈ Icc (0:ℝ) 1 := by
  constructor
  · have hz : velocity 0 = 0 := by simp [velocity]
    exact hz.ge.trans (vel_mono h)
  rcases le_total 1 t with h|h
  · exact (vel_late h).le
  exact (vel_mono h).trans_eq (vel_late le_rfl)

theorem rad_deriv (t : ℝ) : HasDerivAt radius (velocity t) t :=
  (intervalIntegral.integral_hasDerivAt_right (vel_smooth.continuous.intervalIntegrable _ _)
    (vel_smooth.continuous.stronglyMeasurableAtFilter volume _) vel_smooth.continuous.continuousAt).const_add _

theorem rad_smooth : ContDiff ℝ ∞ radius := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (rad_deriv x).differentiableAt,?_⟩
  rw [show deriv radius = velocity from funext fun x => (rad_deriv x).deriv]
  exact vel_smooth
end JSPPenrose.BrayHalf.Rounding
