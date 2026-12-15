import JSPPenrose.ExteriorRadialHessian

/-! Radial contraction near the Euclidean symbol. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

def radialTrace (d : ℝ) (B : CovariantTensor) (v : SpatialPoint) :=
  ∑ i, ∑ j, B i j * ((d+2) * v i * v j - (1 : CovariantTensor) i j)

theorem radialTrace_flat (d : ℝ) {v : SpatialPoint} (hv : ‖v‖ = 1) :
    radialTrace d 1 v = d - 1 := by
  have hs : ∑ i, (v i)^2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    simpa only [hv,one_pow,Real.norm_eq_abs,sq_abs] using h.symm
  simp only [radialTrace,Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,Finset.sum_sub_distrib,mul_assoc,← sq,← Finset.mul_sum,hs]
  norm_num [SpatialIndex]
  ring

theorem radialTrace_continuous (d : ℝ) :
    Continuous (fun z : CovariantTensor × SpatialPoint => radialTrace d z.1 z.2) := by
  unfold radialTrace
  fun_prop

theorem radial_contraction (A : TensorField) (d : ℝ) {x : SpatialPoint} (hx : 0 < ‖x‖) :
    L A (radial d) x = d * radial (d+2) x * radialTrace d (A x) (direction x) := by
  simp only [L,radialTrace,hess_radial d hx,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end JSPPenrose.FixedProfileJet.Exterior
