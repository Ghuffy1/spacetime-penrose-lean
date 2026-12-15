import JSPPenrose.FlatFamily
import JSPPenrose.EndSmallData

/-! Both the original inner band and the annular correction lie in the same compact family. -/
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


variable {g k : TensorField} {R r : ℝ} {G K : Field}

theorem ExteriorConstraints.flat (h : ExteriorConstraints g k r) :
    ∀ᶠ R : ℝ in atTop, ∀ x : E, R/2 ≤ ‖x‖ →
      firstData R g k x ∈ flatFamily := by
  obtain ⟨s,hp,hs⟩ := h.small (by norm_num : (0:ℝ) < 1/20)
  filter_upwards [eventually_gt_atTop (2*s),eventually_gt_atTop (2*r)] with R hr ht
  intro x hx
  obtain ⟨hg,hk⟩ := hs x (by linarith)
  have he {w : ℝ} (hw : ‖x‖*|w| ≤ 1/20) : |R*w| ≤ 1 := by
    rw [abs_mul,abs_of_pos (by linarith : 0 < R)]
    nlinarith only [hw,mul_le_mul_of_nonneg_right (show R ≤ 2*‖x‖ by linarith) (abs_nonneg w)]
  exact flatFamily_mem (h.symm x (by linarith)) hg (fun i j => he (hk i j).1)
    (fun a i j => he ((hk i j).2 a))

theorem FirstClose.flat (h : FirstClose R (1/20) G K) (hs : Symmetric G)
    {x : E} (hx : R ≤ ‖x‖) (hu : ‖x‖ ≤ 4*R) :
    firstData R (toTensor G) (toTensor K) x ∈ flatFamily := by
  obtain ⟨hg,hk⟩ := h x hx hu
  exact flatFamily_mem (fun i j => congrFun (hs i j) x)
    ((matrixError_lower _).trans hg.le)
    (fun i j => (hk i j).1.le.trans (by norm_num))
    (fun a i j => ((hk i j).2 a).le.trans (by norm_num))

theorem flat_comparison {d : FirstData} (hd : d ∈ flatFamily) (v : E) :
    1/2 * ‖v‖^2 ≤ normForm d.1 v ∧ normForm d.1 v ≤ 2 * ‖v‖^2 := by
  have h := mem_closedBall.mp hd.1.1
  rw [dist_eq_norm] at h
  have he : matrixError d.1 ≤ 1/2 := by linarith [matrixError_upper d.1]
  obtain ⟨h₁,h₂⟩ := error_comparison he v
  constructor <;> linarith [sq_nonneg ‖v‖]

end JSPPenrose.RestCorrection
