import JSPPenrose.TraceProjection

/-! Projection of a covariant form equals its full trace minus its value on the unit dual vector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {g : CovariantTensor} {v w : CartesianPoint} {a s b : ℝ}

theorem projected_trace (K : CovariantTensor) (hg : g.PosDef) :
    tensorTrace (tangentMatrix g v 0) K =
      tensorTrace g K - (Real.sqrt (covSquare g v))⁻¹ * ((Real.sqrt (covSquare g v))⁻¹ *
        ∑ i, ∑ j, (g *ᵥ v) i * ((g *ᵥ v) j * K i j)) := by
  have he : (Real.sqrt (covSquare g v))⁻¹ * (Real.sqrt (covSquare g v))⁻¹ =
      (covSquare g v)⁻¹ := by
    rw [← sq,inv_pow,Real.sq_sqrt (covSquare_nonneg hg v)]
  rw [← mul_assoc,he]
  simp only [tangentMatrix,add_zero,tensorTrace,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,vecMulVec_apply,sub_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  simp only [mul_assoc]

end JSPPenrose.FixedProfileJet.Exterior
