import JSPPenrose.TransitionFamily

/-! Smooth pasting across the annulus on which the two models agree. -/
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


variable {R : ℝ} {G K H L : Field} {x : E}

def joined (R : ℝ) (G H : Field) : Field :=
  fun i j z => if ‖z‖ ≤ 5*R then G i j z else H i j z

structure Overlap (R : ℝ) (G H : Field) : Prop where
  left : Regular G
  right : Regular H
  equal : ∀ z : E, 4*R ≤ ‖z‖ → ‖z‖ < 6*R → toTensor G z = toTensor H z

theorem join_left (G H : Field) (hx : ‖x‖ < 5*R) :
    toTensor (joined R G H) =ᶠ[𝓝 x] toTensor G := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with z hz
  ext i j
  have hh : ‖z‖ ≤ 5*R := le_of_lt hz
  simp [joined,toTensor,hh]

theorem Overlap.join_right (h : Overlap R G H) (hr : 0 < R) (hx : 4*R < ‖x‖) :
    toTensor (joined R G H) =ᶠ[𝓝 x] toTensor H := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with z hz
  by_cases ht : ‖z‖ ≤ 5*R
  · rw [← h.equal z (le_of_lt hz) (by linarith)]
    ext i j
    simp [joined,toTensor,ht]
  ext i j
  simp [joined,toTensor,ht]

theorem Overlap.regular (h : Overlap R G H) (hr : 0 < R) : Regular (joined R G H) := by
  intro i j
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases ht : ‖x‖ < 5*R
  · apply (h.left i j).contDiffAt.congr_of_eventuallyEq
    exact (join_left G H ht).mono fun _ hz =>
      congrArg (fun A : CovariantTensor => A i j) hz
  apply (h.right i j).contDiffAt.congr_of_eventuallyEq
  exact (h.join_right hr (by linarith : 4*R < ‖x‖)).mono fun _ hz =>
    congrArg (fun A : CovariantTensor => A i j) hz

theorem joined_symm (R : ℝ) (h : Symmetric G) (u : Symmetric H) :
    Symmetric (joined R G H) := by
  intro i j
  funext z
  rw [joined,joined,h i j,u i j]

theorem margin_congr (hg : toTensor G =ᶠ[𝓝 x] toTensor H)
    (hk : toTensor K =ᶠ[𝓝 x] toTensor L) : margin G K x = margin H L x := by
  simp only [margin,energyDensity_congr hg hk,momentumNormSq,momentumDensity_congr hg hk,
    hg.eq_of_nhds]

end JSPPenrose.RestCorrection
