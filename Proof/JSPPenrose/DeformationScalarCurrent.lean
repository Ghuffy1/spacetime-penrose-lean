import JSPPenrose.DeformationCurrent

/-! The trace equation enters as a scalar multiple of the shift. This calculation uses no second derivative of the trace. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoupledWarp CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {g T K : TensorField} {l f t F : SpatialPoint → ℝ} {x : SpatialPoint}

def scalarCurrent (g : TensorField) (l f t F : SpatialPoint → ℝ) (x : SpatialPoint) :=
  F x • current g g l f t x

theorem Patch.metric_zero (a : Patch g l f t x) (s : SpatialPoint → CartesianPoint) :
    action g g s x = 0 := by
  have h (i : SpatialIndex) : tensorDivergence g g x i = 0 := by
    unfold tensorDivergence
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    rw [metric_compatibility g a.positive a.symm b c i]
    ring
  simp only [action,h,zero_mul,Finset.sum_const_zero]

theorem Patch.metric_mixed (a : Patch g l f t x) (s : SpatialPoint → CartesianPoint) :
    mixed g g s t x = along s t x := by
  rw [mixed_eq g g s t a.positive.isHermitian.isSymm,gradient_as_vector,
    ← pull_gradient a.positive,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr a.positive.det_pos.ne'),Matrix.one_mulVec]
  rfl

theorem Patch.current_metric (a : Patch g l f t x) :
    current g g l f t x = charge g l f t x • slope g l f x := by
  have eu : (g x)⁻¹ *ᵥ tensorVectorCovector g (shiftVector g l f) x = shiftVector g l f x := by
    change (g x)⁻¹ *ᵥ (g x *ᵥ shiftVector g l f x) = _
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr a.positive.det_pos.ne'),Matrix.one_mulVec]
  dsimp only [current,covectorFlux,vectorFlux,charge]
  rw [eu,a.shift,smul_smul,smul_smul]
  congr 1
  ring

theorem Patch.scalar_diff (a : Patch g l f t x) (hF : DifferentiableAt ℝ F x) :
    D1 (scalarCurrent g l f t F) x := (a.current_diff a.g₁).smul hF

theorem Patch.scalar_div (a : Patch g l f t x) (hF : DifferentiableAt ℝ F x) :
    div (scalarCurrent g l f t F) x = charge g l f t x *
      (along (slope g l f) F x + F x *
        (-tensorTrace g (auxiliaryTensor g l f) x + 2 * along (slope g l f) t x)) := by
  have h : (∑ i, partialDerivative i F x * current g g l f t x i) =
      charge g l f t x * along (slope g l f) F x := by
    unfold along
    rw [a.current_metric,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  unfold scalarCurrent
  rw [div_smul hF (a.current_diff a.g₁),h,a.current_div a.g₁ a.positive.isHermitian.isSymm,
    a.metric_zero,pairing_metric a.positive,a.metric_mixed]
  unfold contract tensorTrace
  ring

end JSPPenrose.Deformation
