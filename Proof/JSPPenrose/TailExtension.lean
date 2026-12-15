import JSPPenrose.ChargedSplice
import JSPPenrose.CompactModificationCharges
import JSPPenrose.CoordinateConstraintLocality

/-! Smooth extension of tensors from the end, with exact agreement on a smaller exterior. -/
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

variable {A H : Field} {σ : ℝ}
variable {r : ℝ} {g k : TensorField}

def extend (r : ℝ) (g : TensorField) : Field := fun i j x =>
  (1 - cut (r⁻¹ • x)) * g x i j

theorem extend_equal (hr : 0 < r) (g : TensorField) (x : E) (hx : 3*r < ‖x‖) :
    toTensor (extend r g) x = g x := by
  have hu : 3 ≤ ‖r⁻¹ • x‖ := by
    rw [norm_undo hr]
    exact (le_div_iff₀ hr).mpr hx.le
  ext i j
  simp [toTensor,extend,cut_outer hu]

theorem extend_metric (hr : 0 < r) (g : TensorField) (x : E) (hx : 3*r < ‖x‖) :
    toTensor (restore (extend r (fun y => g y - 1))) x = g x := by
  change 1 + toTensor (extend r (fun y => g y - 1)) x = _
  rw [extend_equal hr _ x hx,add_sub_cancel]

theorem extend_symm (hr : 0 < r)
    (h : ∀ x : E, r < ‖x‖ → ∀ i j, g x i j = g x j i) :
    Symmetric (extend r g) := by
  intro i j
  funext x
  by_cases hx : r < ‖x‖
  · simp only [extend,h x hx i j]
  have hu : ‖r⁻¹ • x‖ ≤ 2 := by
    rw [norm_undo hr,div_le_iff₀ hr]
    linarith
  simp [extend,cut_inner hu]

theorem extend_regular (hr : 0 < r) (h : ∀ x : E, r < ‖x‖ → ContDiffAt ℝ ∞ g x) :
    Regular (extend r g) := by
  intro i j
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : r < ‖x‖
  · have ht : ContDiffAt ℝ ∞ (fun y => g y i j) x :=
      (tensorEntryMap i j).contDiff.contDiffAt.comp x (h x hx)
    exact (contDiffAt_const.sub (cut.smooth.comp (show ContDiff ℝ ∞
      (fun y : E => r⁻¹ • y) by fun_prop)).contDiffAt).mul ht
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖x‖ < 2*r by linarith))] with y hy
  have hu : ‖r⁻¹ • y‖ ≤ 2 := by
    rw [norm_undo hr,div_le_iff₀ hr]
    exact le_of_lt hy
  simp [extend,cut_inner hu]

end JSPPenrose.RestCorrection
