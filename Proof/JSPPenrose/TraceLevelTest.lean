import JSPPenrose.TraceProjectionLimit
import JSPPenrose.TraceTestDerivatives

/-! Signed level expansion in a coordinate chart and continuity on the noncritical locus. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {f φ : SpatialPoint → ℝ} {ψ : ℝ → ℝ} {x : SpatialPoint}
  {g A : TensorField} {s τ : ℝ}

variable {K : TensorField}

def levelTest (g K : TensorField) (s : ℝ) (φ : SpatialPoint → ℝ) (x : SpatialPoint) : ℝ :=
  tangentialValue (g x)⁻¹ (s • K x) (grad φ x) (coordinateHessian g φ x) 0 0

attribute [local irreducible] tangentialValue covSquare

theorem levelTest_continuous (hg : ContDiffAt ℝ ∞ g x) (hp : (g x).PosDef)
    (hk : ContinuousAt K x) (hφ : ContDiffAt ℝ 2 φ x) (hv : grad φ x ≠ 0) (s : ℝ) :
    ContinuousAt (levelTest g K s φ) x := by
  have hG := (inv_smooth hg hp.det_pos.ne').continuousAt
  have hK : ContinuousAt (fun y => s • K y) x := (show ContinuousAt (fun _ : SpatialPoint => s) x from continuousAt_const).smul hk
  have hH := test_hessian_continuous hg hp.det_pos.ne' hφ
  have hV := test_gradient_continuous hφ
  unfold ContinuousAt levelTest
  exact tangential_limit hG.tendsto hV.tendsto hK.tendsto hH.tendsto
    tendsto_const_nhds tendsto_const_nhds (covSquare_pos hp.inv hv)

end JSPPenrose.FixedProfileJet.Exterior
