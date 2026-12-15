import JSPPenrose.SpacelikePatch
import JSPPenrose.PlaneADM

/-! The boost hyperplane as a smooth spacelike patch of the static exterior. -/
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

def Boost.frame (b : Boost) : SliceFrame :=
  spaceFrame b.m b.γ b.time b.spatial (fun _ => b.p)

theorem Boost.p_lt : ‖b.p‖ < b.γ := by nlinarith [b.shell,b.future]

theorem Boost.spatial_injective : Function.Injective b.spatial := by
  intro u v he
  have h := b.expands (u-v)
  rw [map_sub,he,sub_self,norm_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

theorem Boost.time_diff (x : E) : fderiv ℝ b.time x = innerSL ℝ b.p :=
  (innerSL ℝ b.p).fderiv

theorem Boost.slope (x : E) : SliceSlope b.time b.spatial b.γ b.p x := by
  refine ⟨b.p_lt,?_,fun v => ?_⟩
  · rw [b.spatial.fderiv]
    exact b.spatial_injective
  · rw [b.spatial.fderiv,b.time_diff]
    exact b.time_spatial v

theorem Boost.exterior (hx : b.m < ‖x‖) : ExteriorPoint b.m (b.spatial x) :=
  ⟨b.positive, ((half_lt_self b.positive).trans hx).trans_le (b.expands x)⟩

theorem Boost.patch (hx : b.m < ‖x‖) :
    ∀ᶠ z in 𝓝 x, SpacelikePatch b.m b.γ b.time b.spatial (fun _ => b.p) z := by
  filter_upwards [continuousAt_id.norm.eventually (Ioi_mem_nhds hx)] with z hz
  exact ⟨b.time_smooth.contDiffAt,b.spatial.contDiff.contDiffAt,contDiffAt_const,
    b.exterior hz,b.slope z⟩

theorem Boost.frame_regular (hx : b.m < ‖x‖) : RegularSlice b.frame x :=
  patch_regular (b.patch hx)

theorem Boost.frame_vacuum (hx : b.m < ‖x‖) :
    energyDensity b.frame.metric b.frame.form x = 0 ∧
    ∀ i, momentumDensity b.frame.metric b.frame.form x i = 0 :=
  patch_vacuum (b.patch hx)

end JSPPenrose.RestCorrection
