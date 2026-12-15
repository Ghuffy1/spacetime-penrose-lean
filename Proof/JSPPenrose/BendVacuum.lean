import JSPPenrose.BendSlope
import JSPPenrose.FrameGerm

/-! The entire transition is vacuum in the isotropic exterior, for every positive mass. -/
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

variable {b : Boost} (W : BendWindow b) {x : E}

variable {m : ℝ}

def BendWindow.frame (W : BendWindow b) (m : ℝ) :=
  spaceFrame m b.γ W.time W.space W.tilt

theorem BendWindow.patch (hm : 0 < m) (hx : m < ‖x‖) :
    ∀ᶠ z in 𝓝 x, SpacelikePatch m b.γ W.time W.space W.tilt z := by
  filter_upwards [continuousAt_id.norm.eventually (Ioi_mem_nhds hx)] with z hz
  have hp : 0 < ‖z‖ := hm.trans hz
  exact ⟨W.time_smooth hp,W.space_smooth hp,W.tilt_smooth hp,⟨hm,
    ((half_lt_self hm).trans hz).trans_le (W.expands z)⟩,W.slope hp⟩

theorem BendWindow.regular (hm : 0 < m) (hx : m < ‖x‖) : RegularSlice (W.frame m) x :=
  patch_regular (W.patch hm hx)

theorem BendWindow.vacuum (hm : 0 < m) (hx : m < ‖x‖) :
    energyDensity (W.frame m).metric (W.frame m).form x = 0 ∧
    ∀ i, momentumDensity (W.frame m).metric (W.frame m).form x i = 0 :=
  patch_vacuum (W.patch hm hx)

theorem BendWindow.dec (hm : 0 < m) (hx : m < ‖x‖) :
    dominantEnergyAt (W.frame m).metric (W.frame m).form x := by
  obtain ⟨he,hp⟩ := W.vacuum hm hx
  simp [dominantEnergyAt,momentumNormSq,hp,he]

end JSPPenrose.RestCorrection
