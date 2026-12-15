import JSPPenrose.BlendEstimates
import JSPPenrose.LinearBlend

/-! The scaled input interval and the matched pair of smooth end extensions for the annular construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {T : Type*} {B : T → ℝ}

variable {R : T → ℝ} {A G H L : Field}

def window : Set E := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 4}

theorem compact_window : IsCompact window := by
  have he : window = {x : E | 1 ≤ ‖x‖} ∩ closedBall 0 4 := by
    ext x
    simp [window,mem_closedBall]
  rw [he]
  exact (isCompact_closedBall (0:E) 4).inter_left (isClosed_le continuous_const continuous_norm)

theorem band_in_window : band ⊆ window :=
  fun _ hx => ⟨(band_inside hx).1.le,(band_inside hx).2.le⟩

structure ScaledPair (R B : T → ℝ) (A G H L : Field) : Prop where
  outerMetric : ShellField B window 2 (fun t => zoom (R t) 1 G)
  innerMetric : ShellField B window 2 (fun t => zoom (R t) 1 A)
  outerTensor : ShellField B window 1 (fun t => zoom (R t) (R t) L)
  innerTensor : ShellField B window 1 (fun t => zoom (R t) (R t) H)
  matched : Matched (A-G) (H-L)

theorem ScaledPair.repair (h : ScaledPair R B A G H L) :
    Nonempty (LinearRepair R B (A-G) (H-L)) := by
  apply h.matched.corrections
  · intro i j
    simp_rw [zoom_sub]
    exact ((h.innerMetric.sub h.outerMetric) i j).restrict band_in_window
  · intro i j
    simp_rw [zoom_sub]
    exact ((h.innerTensor.sub h.outerTensor) i j).restrict band_in_window

theorem ShellField.combined {n : ℕ} {U V W : T → Field}
    (hu : ShellField B window n U) (hv : ShellField B window n V)
    (hw : JetField B n W) :
    ShellField B window n (fun t => combine (U t) (V t) (W t)) := by
  intro i j
  exact ((hv i j).add (((hu.sub hv) i j).mul cut.smooth compact_window)).sub
    ((hw i j).restrict window)

end JSPPenrose.RestCorrection
