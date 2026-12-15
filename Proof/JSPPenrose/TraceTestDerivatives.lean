import JSPPenrose.TraceContact
import JSPPenrose.ExteriorState

/-! Continuity of the covariant Hessian and the test covector in a physical chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f φ : SpatialPoint → ℝ} {ψ : ℝ → ℝ} {x : SpatialPoint}
  {g A : TensorField} {s τ : ℝ}

theorem test_gradient_continuous (hφ : ContDiffAt ℝ 2 φ x) :
    ContinuousAt (grad φ) x :=
  continuousAt_pi.mpr fun i => (partial_diff hφ i).continuousAt

theorem test_hessian_continuous (hg : ContDiffAt ℝ ∞ g x) (hd : (g x).det ≠ 0)
    (hφ : ContDiffAt ℝ 2 φ x) : ContinuousAt (coordinateHessian g φ) x := by
  have h (i : SpatialIndex) : ContDiffAt ℝ 1 (partialD i φ) x :=
    (hφ.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const
  have h' (i j : SpatialIndex) : ContinuousAt (partialD i (partialD j φ)) x :=
    (((h j).fderiv_right (m:=0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  change ContinuousAt (fun y => partialD i (partialD j φ) y -
    ∑ k, coordinateChristoffel g y k i j * partialD k φ y) x
  apply (h' i j).sub
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun k _ => ?_
  exact ((contDiffAt_coordinateChristoffel hg hd k i j).continuousAt.mul (h k).continuousAt).tendsto

end JSPPenrose.FixedProfileJet.Exterior
