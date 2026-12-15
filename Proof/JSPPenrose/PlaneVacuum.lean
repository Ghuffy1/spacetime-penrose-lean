import JSPPenrose.PlaneForm
import JSPPenrose.OriginalSplice

/-! Vacuum, positive definiteness, the dominant energy condition and integrable constraints for the explicit reference at infinity. -/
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

local notation "V" => World
local notation "∂ᵥ" => spacePart

variable (b : Boost) {x : E}

theorem Boost.plane_vacuum (hx : b.m < ‖x‖) :
    energyDensity b.planeMetric b.planeK x = 0 ∧
    ∀ i, momentumDensity b.planeMetric b.planeK x i = 0 := by
  have hf : b.frame.form =ᶠ[𝓝 x] b.planeK :=
    coordinate_tail_germ b.m (fun _ hz => b.plane_form hz) hx
  have hg : b.frame.metric =ᶠ[𝓝 x] b.planeMetric := by rw [b.plane_metric]
  obtain ⟨he,hp⟩ := b.frame_vacuum hx
  exact ⟨(energyDensity_congr hg hf).symm.trans he,fun i =>
    (momentumDensity_congr hg hf i).symm.trans (hp i)⟩

theorem Boost.plane_pos (hx : b.m < ‖x‖) : (b.planeMetric x).PosDef := by
  rw [← b.plane_metric]
  exact (b.frame_regular hx).here.positive

theorem Boost.plane_dec (hx : b.m < ‖x‖) : dominantEnergyAt b.planeMetric b.planeK x := by
  obtain ⟨he,hp⟩ := b.plane_vacuum hx
  simp [dominantEnergyAt,momentumNormSq,hp,he]

theorem vanishing_onEnd {u : E → ℝ} {r : ℝ} (h : ∀ x, r < ‖x‖ → u x = 0) : OnEnd u := by
  have hz : OnEnd (fun _ => 0) := ⟨r,integrableOn_zero⟩
  exact hz.replace (r := r) fun z he => (h z he).symm

theorem Boost.plane_constraints : ExteriorConstraints b.planeMetric b.planeK b.m := by
  have hn (x : E) (hx : b.m < ‖x‖) := norm_pos_iff.mp (b.positive.trans hx)
  refine ⟨b.positive,fun x hx => b.metric_smooth (hn x hx),
    fun x hx => b.form_smooth (hn x hx) (b.outer_scale hx),
    fun x _ => b.plane_symm x,fun x _ => b.form_symm x,
    ⟨1,by norm_num,(b.plane_decay 2).1,?_⟩,vanishing_onEnd (r := b.m)
      (fun _ hx => (b.plane_vacuum hx).1),fun i => vanishing_onEnd (r := b.m)
      (fun _ hx => (b.plane_vacuum hx).2 i)⟩
  rw [show (1:ℝ) + 1 = 2 by norm_num]
  exact (b.plane_decay 1).2

end JSPPenrose.RestCorrection
