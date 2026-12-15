import JSPPenrose.ExactRescaling

/-! Under the change x = R y the connection gains one power of R and Ricci gains two. -/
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

variable {G K : Field} {R : ℝ}

theorem zoom_partial {G : Field} (h : Regular G) (R c : ℝ) (i j k : I) (x : E) :
    ∂ₑ k (fun z => toTensor (zoom R c G) z i j) x =
      (c*R) * ∂ₑ k (G i j) (R • x) :=
  congrFun (part_zoom (h i j) k R c) x

theorem zoom_gamma (h : Regular G) (R : ℝ) (i j k : I) (x : E) :
    coordinateChristoffel (toTensor (zoom R 1 G)) x i j k =
      R * coordinateChristoffel (toTensor G) (R • x) i j k := by
  rw [coordinateChristoffel,coordinateChristoffel,zoom_one,← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [zoom_partial h,zoom_partial h,zoom_partial h]
  simp only [toTensor,Matrix.of_apply]
  ring

theorem zoom_gamma_partial (h : Regular G) (hr : 0 < R) (a i j k : I) (x : E) :
    ∂ₑ a (fun z => coordinateChristoffel (toTensor (zoom R 1 G)) z i j k) x =
      R^2 * ∂ₑ a (fun z => coordinateChristoffel (toTensor G) z i j k) (R • x) := by
  simp_rw [zoom_gamma h]
  exact derivative_zoom (fun z => coordinateChristoffel (toTensor G) z i j k) hr a x

theorem zoom_ricci (h : Regular G) (hr : 0 < R) (i j : I) (x : E) :
    coordinateRicci (toTensor (zoom R 1 G)) x i j =
      R^2 * coordinateRicci (toTensor G) (R • x) i j := by
  rw [coordinateRicci,coordinateRicci,mul_add,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    rw [zoom_gamma_partial h hr,zoom_gamma_partial h hr,mul_sub]
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    simp only [zoom_gamma h]
    ring

theorem zoom_curvature (h : Regular G) (hr : 0 < R) (x : E) :
    coordinateScalarCurvature (toTensor (zoom R 1 G)) x =
      R^2 * coordinateScalarCurvature (toTensor G) (R • x) := by
  simp only [coordinateScalarCurvature,zoom_ricci h hr,zoom_one,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end JSPPenrose.RestCorrection
