import JSPPenrose.SegmentSpeed

/-! Smooth weighted time integrals and derivative transfer at the two ends of a segment. -/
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

def avg (w : ℝ → ℝ) (y : E) : ℝ := ∫ s in (0:ℝ)..(1/2), w s * D.push s y

theorem weighted_smooth {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (Function.uncurry (fun z s => w s * D.push s z)) := by
  have h := D.smooth_push.comp (show ContDiff ℝ ∞ (fun p : E × ℝ => (p.2,p.1)) by fun_prop)
  exact ((hw.comp contDiff_snd).mul h)

theorem smooth_avg {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (D.avg w) := by
  unfold avg
  simp_rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1/2 by norm_num)]
  exact (D.weighted_smooth hw).parametric_integral isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne

theorem partial_avg {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (i : I) :
    ∂ₑ i (D.avg w) y = ∫ s in (0:ℝ)..(1/2), w s * ∂ₑ i (D.push s) y := by
  unfold partialDerivative avg
  simp_rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1/2 by norm_num)]
  rw [differentiate_bounded_integral (D.weighted_smooth hw) isCompact_Icc Ioc_subset_Icc_self]
  apply integral_congr_ae
  filter_upwards with s
  rw [(((D.smooth_at_time s).differentiable (by simp) y).hasFDerivAt.const_mul (w s)).fderiv]
  rfl

theorem partial_avg_dz {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (i : I) :
    ∂ₑ i (D.avg w) = (D.dz i).avg (fun s => w s * stretch s) := by
  funext y
  rw [D.partial_avg y hw]
  unfold avg
  simp_rw [D.push_dz,mul_assoc]

theorem partial_avg_dx (i : I) :
    ∂ₑ i (D.avg id) = (D.dx i).avg (fun _ => 1) := by
  funext y
  rw [D.partial_avg y contDiff_id]
  unfold avg
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by norm_num)] at hs
  simp only [id_eq,D.push_dx s y i hs.2,one_mul]

theorem partial_continuous (i : I) :
    Continuous (fun s => ∂ₑ i (D.push s) y) := by
  simp_rw [D.push_dz]
  exact smooth_stretch.continuous.mul ((D.dz i).smooth_at_position y).continuous

theorem vel_mid (i : I) : (D.vel i).push (1/2) y = -(D.flip.vel i).push (1/2) y := by
  rw [(D.vel i).push_mid]
  unfold push
  rw [←integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  simp only [kernel,flip,vel,Prod.swap_prod_mk]
  ring

end JSPPenrose.RestCorrection.Density
