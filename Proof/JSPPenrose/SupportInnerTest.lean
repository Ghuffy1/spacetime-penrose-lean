import JSPPenrose.TraceReverseTest
import JSPPenrose.TraceStrictTest

/-! Adding a positive quartic without changing the defining jet at the center. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f φ : SpatialPoint → ℝ} {ψ : ℝ → ℝ} {x : SpatialPoint}
  {g A : TensorField} {s τ : ℝ}

def innerTest (φ : SpatialPoint → ℝ) (x : SpatialPoint) :=
  fun z => -strictTest (fun u => -φ u) x z

theorem innerTest_eq (φ : SpatialPoint → ℝ) (x z : SpatialPoint) :
    innerTest φ x z = φ z + ‖z-x‖^2*‖z-x‖^2 := by
  unfold innerTest strictTest
  ring

theorem innerTest_jets (g : TensorField) (hf : ContDiffAt ℝ 2 φ x) :
    ContDiffAt ℝ 2 (innerTest φ x) x ∧ grad (innerTest φ x) x = grad φ x ∧
    coordinateHessian g (innerTest φ x) x = coordinateHessian g φ x := by
  have h := strictTest_jets g hf.neg
  refine ⟨(strictTest_reg hf.neg).neg,?_,?_⟩
  · unfold innerTest
    rw [dual_grad_neg,h.1,dual_grad_neg,neg_neg]
  · unfold innerTest
    rw [SheetReflection.mirror_hessian (G:=g) EventuallyEq.rfl,h.2,
      SheetReflection.mirror_hessian (G:=g) EventuallyEq.rfl,neg_neg]

end JSPPenrose.FixedProfileJet.Exterior
