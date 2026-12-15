import JSPPenrose.BrayHalfInteriorBound

/-! Coefficient bounds on a ball where the metric has small scaled derivatives. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Diffuse.Capacity
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Matrix.Norms.Elementwise
open CompactFlatHessian
variable {G A : TensorField} {L : SpatialPoint → SpatialPoint}
  {u : SpatialPoint → ℝ} {x z : SpatialPoint} {B R q r : ℝ}

structure MetricControl (G : TensorField) (x : SpatialPoint) : Prop where
  smooth : ContDiffAt ℝ ∞ G x
  pos : (G x).PosDef
  inv : ‖(G x)⁻¹‖ ≤ 2
  close : ‖coordinatePrincipal G x - 1‖ ≤ 1 / 6
  first : ‖fderiv ℝ G x‖ ≤ 1
  second : ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ 1

def coeffBound : ℝ := 2 + 108 * ‖RegularizedNorm.matrixOperatorMap‖ + 20000 * ‖coordinateDriftLift‖

theorem coeffBound_one : 1 ≤ coeffBound := by
  unfold coeffBound
  linarith only [norm_nonneg RegularizedNorm.matrixOperatorMap,norm_nonneg coordinateDriftLift]

theorem MetricControl.inverse (h : MetricControl G x) :
    ‖fderiv ℝ (fun y => (G y)⁻¹) x‖ ≤ 108 := by
  have hd := h.pos.det_pos.ne'
  have hs := contDiffAt_tensor_inverse h.smooth hd
  have h₁ (i) : ‖tensorPartialDerivative i (fun y => (G y)⁻¹) x‖ ≤ 36 := by
    refine (norm_tensorPartialDerivative_inverse_le h.smooth hd i).trans ?_
    have hi := (tensorPartialDerivative_norm_le (h.smooth.differentiableAt (by simp)) i).trans h.first
    calc
      _ ≤ 9 * (2:ℝ)^2 * 1 := by gcongr; exact h.inv
      _ = 36 := by norm_num
  exact (norm_fderiv_tensor_le_of_axis_bounds (hs.differentiableAt (by simp))
    (by norm_num : (0:ℝ) ≤ 36) h₁).trans (by norm_num)

theorem MetricControl.christoffel (h : MetricControl G x) (i j k : SpatialIndex) :
    ‖coordinateChristoffel G x i j k‖ ≤ 9 := by
  refine (norm_coordinateChristoffel_le (h.smooth.differentiableAt (by simp)) i j k).trans ?_
  have h₁ := h.inv
  have h₂ := h.first
  calc
    _ ≤ (9 / 2:ℝ) * 2 * 1 := by gcongr
    _ = 9 := by norm_num

theorem MetricControl.christoffel_deriv (h : MetricControl G x) (i j k : SpatialIndex) :
    ‖fderiv ℝ (fun y => coordinateChristoffel G y i j k) x‖ ≤ 495 := by
  refine (norm_fderiv_coordinateChristoffel_le h.smooth h.pos.det_pos.ne' i j k).trans ?_
  have h₁ := h.inv
  have h₂ := h.first
  have h₃ := h.second
  have h₄ := h.inverse
  calc
    _ ≤ (9 / 2:ℝ) * (2 * 1 + 1 * 108) := by gcongr
    _ = 495 := by norm_num

theorem MetricControl.interior (h : MetricControl G x) (hB : coeffBound ≤ B) :
    InteriorControl B (fun y => (G y)⁻¹) (coordinateLaplacianDrift G) x := by
  have hs := contDiffAt_tensor_inverse h.smooth h.pos.det_pos.ne'
  have hi := h.inverse
  have h₁ := h.inv
  have h₂ := norm_nonneg RegularizedNorm.matrixOperatorMap
  have h₃ := norm_nonneg coordinateDriftLift
  unfold coeffBound at hB
  refine ⟨hs,(coordinateLaplacianDrift_contDiffAt h.smooth h.pos.det_pos.ne').of_le (by simp),
    h.close,?_,?_,?_,?_,coordinatePrincipal_symmetric h.pos⟩
  · have h₀ := norm_add_le (coordinatePrincipal G x - 1) 1
    rw [sub_add_cancel,show ‖(1 : SpatialPoint →L[ℝ] SpatialPoint)‖ = 1 by simp] at h₀
    change ‖coordinatePrincipal G x‖ ≤ B
    linarith only [h.close,h₀,h₂,h₃,hB]
  · change ‖fderiv ℝ (RegularizedNorm.matrixOperatorMap ∘ (fun y => (G y)⁻¹)) x‖ ≤ B
    rw [fderiv_comp x RegularizedNorm.matrixOperatorMap.differentiableAt
      (hs.differentiableAt (by simp)),RegularizedNorm.matrixOperatorMap.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left hi h₂).trans (by linarith only [h₂,h₃,hB])
  · refine (norm_coordinateLaplacianDrift_le (by norm_num : (0:ℝ) ≤ 9) h.christoffel).trans ?_
    calc
      _ ≤ ‖coordinateDriftLift‖ * (9 * 2 * 9) := by gcongr
      _ ≤ B := by linarith only [h₂,h₃,hB]
  refine (norm_fderiv_coordinateLaplacianDrift_le h.smooth h.pos.det_pos.ne'
    (by norm_num : (0:ℝ) ≤ 9) (by norm_num : (0:ℝ) ≤ 495)
    h.christoffel h.christoffel_deriv).trans ?_
  calc
    _ ≤ ‖coordinateDriftLift‖ * (9 * (2 * 495 + 9 * 108)) := by gcongr
    _ ≤ B := by linarith only [h₂,h₃,hB]

end JSPPenrose.BrayHalf.Diffuse.Capacity
