import JSPPenrose.StaticSlice
import JSPPenrose.BendVacuum
import JSPPenrose.PlaneForm

/-! Near the two ends of the transition the data agree exactly with the boost and static expressions. -/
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

def Boost.atMass (b : Boost) (m : ℝ) (hm : 0 < m) : Boost := { b with m := m, positive := hm }

theorem BendWindow.start_time (hx : 0 < ‖x‖) (he : ‖x‖ < 6) :
    W.time =ᶠ[𝓝 x] b.time := by
  filter_upwards [continuousAt_id.norm.eventually (Ioo_mem_nhds hx he)] with z hz
  rw [time,W.inner ‖z‖ hz.1 (le_of_lt hz.2),one_mul]

theorem BendWindow.start_tilt (hx : 0 < ‖x‖) (he : ‖x‖ < 6) :
    W.tilt x = b.p := by
  have hf : W.χ =ᶠ[𝓝 ‖x‖] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds hx he] with u hu
    exact W.inner u hu.1 hu.2.le
  simp only [tilt,grad,W.inner _ hx he.le,hf.deriv_eq,deriv_const',one_smul,zero_mul,zero_smul,
    add_zero,b.tilt_plane]

theorem BendWindow.start (hm : 0 < m) (hx : m < ‖x‖) (he : ‖x‖ < 6) :
    (W.frame m).metric x = (b.atMass m hm).planeMetric x ∧
    (W.frame m).form x = (b.atMass m hm).planeK x := by
  have ht := W.start_time (hm.trans hx) he
  have hy : W.space =ᶠ[𝓝 x] b.spatial := by
    filter_upwards [ht] with z hz
    rw [space,hz,b.spatial_apply]
  let a := b.atMass m hm
  have h : (W.frame m).metric x = a.frame.metric x ∧ (W.frame m).form x = a.frame.form x :=
    frame_germ m b.γ (Q := fun _ => b.p) ht hy (W.start_tilt (hm.trans hx) he)
  rw [a.plane_metric,a.plane_form (show a.m < ‖x‖ from hx)] at h
  exact h

theorem BendWindow.finish (m : ℝ) (he : W.outer < ‖x‖) :
    (W.frame m).metric x = staticMetric m x ∧ (W.frame m).form x = 0 := by
  have ht : W.time =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuousAt_id.norm.eventually (Ioi_mem_nhds he)] with z hz
    rw [time,W.rest ‖z‖ (le_of_lt hz),zero_mul]
  have hy : W.space =ᶠ[𝓝 x] id := by
    filter_upwards [ht] with z hz
    simp [space,hz]
  have hp : W.tilt x = 0 := by
    have hf : W.χ =ᶠ[𝓝 ‖x‖] fun _ => 0 :=
      (lt_mem_nhds he).mono fun _ hz => W.rest _ hz.le
    simp [tilt,grad,Boost.tilt,W.rest _ he.le,hf.deriv_eq]
  have h : (W.frame m).metric x = (staticFrame m b.γ).metric x ∧
      (W.frame m).form x = (staticFrame m b.γ).form x :=
    frame_germ m b.γ (Q := fun _ => 0) ht hy hp
  rw [static_metric,static_form] at h
  exact h

end JSPPenrose.RestCorrection
