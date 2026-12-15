import JSPPenrose.SegmentAverage

/-! The weighted divergence identity by the fundamental theorem of calculus. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace JSPPenrose.RestCorrection.Density
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable (D : Density) (t : ℝ) (y x : E)

theorem div_weighted {w : ℝ → ℝ} {a : ℝ} (hw : ContDiff ℝ ∞ w)
    (hw' : ∀ s, HasDerivAt w a s) :
    (∑ j, ∂ₑ j ((D.vel j).avg w) y) =
      w (1/2) * D.push (1/2) y - w 0 * D.push 0 y - a * D.avg (fun _ => 1) y := by
  have hv (j : I) : Continuous (fun s => w s * ∂ₑ j ((D.vel j).push s) y) :=
    hw.continuous.mul ((D.vel j).partial_continuous y j)
  have hsum := continuous_finsetSum Finset.univ (fun j _ => hv j)
  have hp : Continuous (fun s => a * D.push s y) := (continuous_const (y := a)).mul (D.smooth_at_position y).continuous
  have hFTC : (∫ s in (0:ℝ)..(1/2), a * D.push s y +
      ∑ j, w s * ∂ₑ j ((D.vel j).push s) y) =
      w (1/2) * D.push (1/2) y - w 0 * D.push 0 y := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => w s * D.push s y)
      _ ((hp.add hsum).intervalIntegrable _ _)
    intro s hs
    rw [uIcc_of_le (by norm_num)] at hs
    simpa only [Finset.mul_sum,Pi.add_apply] using! (hw' s).fun_mul (D.push_speed s y hs.2)
  rw [intervalIntegral.integral_add (hp.intervalIntegrable _ _) (hsum.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun j _ => (hv j).intervalIntegrable _ _)] at hFTC
  simp_rw [partial_avg _ _ hw]
  unfold avg
  simp only [one_mul]
  linear_combination hFTC

theorem div_unweighted :
    (∑ j, ∂ₑ j ((D.vel j).avg (fun _ => 1)) y) =
      D.push (1/2) y - D.push 0 y := by
  simpa using D.div_weighted y contDiff_const (fun s => hasDerivAt_const s (1:ℝ))

theorem div_late :
    (∑ j, ∂ₑ j ((D.vel j).avg id) y) =
      1/2 * D.push (1/2) y - D.avg (fun _ => 1) y := by
  simpa using D.div_weighted y contDiff_id (fun s => hasDerivAt_id s)

theorem div_early :
    (∑ j, ∂ₑ j ((D.vel j).avg (fun s => 1-s)) y) =
      1/2 * D.push (1/2) y - D.push 0 y + D.avg (fun _ => 1) y := by
  rw [D.div_weighted y (by fun_prop) (fun s => (hasDerivAt_id' s).const_sub 1)]
  ring

end JSPPenrose.RestCorrection.Density
