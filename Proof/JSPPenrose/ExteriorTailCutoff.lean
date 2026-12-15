import JSPPenrose.ExteriorRadialScale
import JSPPenrose.DeGiorgiBallCutoff

/-! Smooth cutoffs between two radii with a derivative bound independent of both radii after radial scaling. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open MeasureTheory DeGiorgi

def disk (R : ℝ) : SpatialPoint → ℝ := ballCutoff 0 R (2*R)
def window (a R : ℝ) (x : SpatialPoint) := disk R x - disk a x

theorem disk_smooth (R : ℝ) : ContDiff ℝ 1 (disk R) :=
  (ballCutoff_smooth _ _ _).of_le (by simp)

theorem window_smooth (a R : ℝ) : ContDiff ℝ 1 (window a R) :=
  (disk_smooth R).sub (disk_smooth a)

variable {a R : ℝ} {x : SpatialPoint}

theorem disk_inner (hr : 0 < R) (h : ‖x‖ ≤ R) : disk R x = 1 :=
  ballCutoff_eq_one _ hr.le (by linarith) (by simpa only [mem_closedBall,dist_zero_right] using h)

theorem disk_outer (hr : 0 < R) (h : 2*R ≤ ‖x‖) : disk R x = 0 :=
  ballCutoff_eq_zero _ hr.le (by linarith) (by simpa only [dist_zero_right] using h)

theorem window_plateau (ha : 0 < a) (h : 2*a ≤ ‖x‖) (hu : ‖x‖ ≤ R) :
    window a R x = 1 := by
  have hR : 0 < R := (by positivity : 0 < 2*a).trans_le (h.trans hu)
  rw [window,disk_inner hR hu,disk_outer ha h,sub_zero]

theorem window_bounded (a R : ℝ) (x : SpatialPoint) : |window a R x| ≤ 1 := by
  have hr : 0 ≤ disk R x ∧ disk R x ≤ 1 := ballCutoff_bounds _ _ _ _
  have ha : 0 ≤ disk a x ∧ disk a x ≤ 1 := ballCutoff_bounds _ _ _ _
  unfold window
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem window_support (ha : 0 < a) (hr : a ≤ R) (h : x ∈ tsupport (window a R)) :
    a ≤ ‖x‖ ∧ ‖x‖ ≤ 2*R := by
  have hR := ha.trans_le hr
  constructor
  · by_contra! hn
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) h
    filter_upwards [continuous_norm.continuousAt.eventually_lt_const hn] with y hy
    rw [window,disk_inner hR (hy.le.trans hr),disk_inner ha hy.le,sub_self]
    rfl
  · by_contra! hn
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) h
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hn] with y hy
    rw [window,disk_outer hR hy.le,disk_outer ha (by linarith),sub_self]
    rfl

theorem window_compact (ha : 0 < a) (hr : a ≤ R) : HasCompactSupport (window a R) := by
  apply (isCompact_closedBall (0:SpatialPoint) (2*R)).of_isClosed_subset (isClosed_tsupport _)
  intro y hy
  simpa only [mem_closedBall,dist_zero_right] using (window_support ha hr hy).2

end JSPPenrose.FixedProfileJet.Exterior
