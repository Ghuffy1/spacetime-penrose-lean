import JSPPenrose.AMOuterSaddle
import JSPPenrose.GapLowerScale

/-! Negative tangential trace on the central disk of the scaled neck. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Sheets

open FixedProfileJet Matrix
open scoped Matrix.Norms.Elementwise
variable {p z w : SpatialPoint} {d : SpatialPoint →L[ℝ] ℝ}
    {e : SpatialIndex} {s k ρ δ : ℝ} {g K : TensorField}
open FixedProfileJet.Exterior FixedProfileJet.ExhaustionData.SupportGap

def raw (w : SpatialPoint) : CartesianPoint := fun i => w i

theorem norm_raw (w : SpatialPoint) : raw w ⬝ᵥ raw w = ‖w‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [raw,dotProduct,sq]

theorem size_slope (h : |d (spatialDirection e)| = 1) : 1 ≤ slope d ⬝ᵥ slope d := by
  have he : slope d e * slope d e = 1 := by
    rw [← sq,slope,← sq_abs,h,one_pow]
  exact he.symm.trans_le (Finset.single_le_sum (f:=fun i => slope d i * slope d i)
    (fun i _ => mul_self_nonneg _) (Finset.mem_univ e))

theorem norm_disk (hw : ‖w‖ = 1) : covSquare 1 (raw w) = 1 := by
  rw [covSquare,one_mulVec,norm_raw,hw,one_pow]

theorem trace_disk (hw : ‖w‖ = 1) :
    FixedProfileJet.tensorTrace (tangentMatrix 1 (raw w) 0) 1 = 2 := by
  have hn := norm_raw w
  rw [hw,one_pow] at hn
  rw [contract_trace,transpose_one,mul_one,tangentMatrix,norm_disk hw,
    add_zero,inv_one,one_smul,one_mulVec,trace_sub,trace_one]
  change _ - raw w ⬝ᵥ raw w = _
  rw [hn]
  norm_num [SpatialIndex]

theorem slope_disk (hw : ‖w‖ = 1) (hd : d w = 0) :
    FixedProfileJet.tensorTrace (tangentMatrix 1 (raw w) 0)
      (vecMulVec (slope d) (slope d)) = slope d ⬝ᵥ slope d := by
  rw [show FixedProfileJet.tensorTrace (tangentMatrix 1 (raw w) 0)
      (vecMulVec (slope d) (slope d)) =
      covSquare (tangentMatrix 1 (raw w) 0) (slope d) from covSquare_eq _ _]
  rw [covSquare,tangentMatrix,norm_disk hw,add_zero,inv_one,one_smul,one_mulVec,
    sub_mulVec,one_mulVec,vecMulVec_mulVec,show raw w ⬝ᵥ slope d = 0 from
      (dot_slope d w).trans hd,MulOpposite.op_zero,zero_smul,sub_zero]

theorem saddle_negative (g : TensorField) (p : SpatialPoint)
    (hw : ‖w‖ = 1) (hd : d w = 0) (he : |d (spatialDirection e)| = 1) :
    tangentialValue 1 0 (raw w) (coordinateHessian g (saddle p d) p) 0 0 < 0 := by
  rw [tangentialValue,saddle_hessian,norm_disk hw,add_zero,Real.sqrt_one,inv_one,one_mul,
    contract_sub,contract_smul',contract_smul',trace_disk hw,slope_disk hw hd,
    show FixedProfileJet.tensorTrace (tangentMatrix 1 (raw w) 0) 0 = 0 by
      simp [FixedProfileJet.tensorTrace]]
  linarith only [size_slope he]

theorem scale_projection (G T H : CovariantTensor) (v : CartesianPoint)
    (hr : 0 < ρ) :
    ρ * tangentialValue G T (ρ • v) H 0 0 =
      tangentialValue G (ρ • T) v H 0 0 := by
  unfold tangentialValue
  rw [tangent_scale hr.ne',covSquare_scale,add_zero,add_zero,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hr.le,mul_inv,contract_smul']
  field_simp

end Sheets

end JSPPenrose.AMOuter.Curvature
