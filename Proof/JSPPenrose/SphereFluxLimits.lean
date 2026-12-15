import JSPPenrose.FreeFlux
import JSPPenrose.BoostedFlux

/-! Linearity and locality at infinity of the surface flux. -/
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


def FluxLimit (f : E → ℝ) (u : ℝ) := Tendsto (fun r => coordinateSphereIntegral r f) atTop (𝓝 u)

variable {f g : E → ℝ} {u v : ℝ}

theorem FluxLimit.near {r : ℝ} (h : FluxLimit f u) (he : ∀ z : E, r < ‖z‖ → f z = g z) :
    FluxLimit g u := by
  apply Tendsto.congr' _ h
  filter_upwards [eventually_gt_atTop r,eventually_gt_atTop (0:ℝ)] with t ht hp
  unfold coordinateSphereIntegral
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  apply he
  rwa [norm_coordinateSpherePoint hp.le]

theorem FluxLimit.scale (h : FluxLimit f u) (a : ℝ) :
    FluxLimit (fun x => a*f x) (a*u) := by
  apply (Tendsto.const_mul a h).congr'
  filter_upwards with t
  unfold coordinateSphereIntegral
  rw [integral_const_mul]
  ring

theorem radial_continuous {F : E → CartesianPoint} (hf : Continuous F) :
    ContinuousOn (radialContraction F) {x : E | (0:ℝ) < ‖x‖} := by
  intro x hx
  exact (continuousAt_radialContraction (field := F) (fun i =>
    ((continuous_apply i).comp hf).continuousAt) (norm_pos_iff.mp hx)).continuousWithinAt

theorem FluxLimit.radial_mix {F G : E → CartesianPoint} (hf : Continuous F) (hg : Continuous G)
    (h : FluxLimit (radialContraction F) u) (k : FluxLimit (radialContraction G) v)
    (a c : ℝ) :
    FluxLimit (fun x => a * radialContraction F x + c * radialContraction G x) (a*u+c*v) := by
  apply ((Tendsto.const_mul a h).add (Tendsto.const_mul c k)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hu := (integrable_on_coordinateSphere (radial_continuous hf) ht ht).const_mul a
  have hv := (integrable_on_coordinateSphere (radial_continuous hg) ht ht).const_mul c
  unfold coordinateSphereIntegral
  rw [integral_add hu hv,integral_const_mul,integral_const_mul]
  ring

theorem FluxLimit.perturb {s a : ℝ} (h : FluxLimit f u) (hf : ContinuousOn f {x : E | s < ‖x‖})
    (hg : ContinuousOn g {x : E | s < ‖x‖}) (ha : 2 < a)
    (hfg : TailOrder a (fun x => g x - f x)) :
    FluxLimit g u := by
  obtain ⟨C,_,r,hr,hb⟩ := hfg
  have ht := coordinateSphereIntegral_tendsto_zero_of_power_decay _ _ _ _ ha
    (one_pos.trans_le hr) hb
  have hv := ht.add h
  rw [zero_add] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop s,eventually_gt_atTop (0:ℝ)] with t hs hp
  rw [coordinateSphereIntegral_sub _ _ _ (integrable_on_coordinateSphere hg hp hs)
    (integrable_on_coordinateSphere hf hp hs),sub_add_cancel]

end JSPPenrose.RestCorrection
