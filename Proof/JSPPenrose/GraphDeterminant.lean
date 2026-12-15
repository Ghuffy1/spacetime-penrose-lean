import JSPPenrose.ConformalBaseDerivative
import JSPPenrose.ConformalDelta

/-! Volume distortion of the graph metric as an identity of ordinary coordinate determinants. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.Deformation
open Set Filter Matrix WarpedGraph CoordinateConformal
open scoped Topology ContDiff Matrix.Norms.Elementwise

theorem determinant_rank_one (p q : CartesianPoint) (a : ℝ) :
    (1 + a • Matrix.vecMulVec q p : CovariantTensor).det = 1 + a * (p ⬝ᵥ q) := by
  simp [Matrix.det_fin_three,Matrix.vecMulVec_apply,
    Matrix.smul_apply,smul_eq_mul,dotProduct,SpatialIndex,Fin.sum_univ_succ]
  ring

theorem determinant_update {g : CovariantTensor} (hg : g.PosDef) (p : CartesianPoint) (a : ℝ) :
    (g + a • Matrix.vecMulVec p p).det = g.det * (1 + a * (p ⬝ᵥ (g⁻¹ *ᵥ p))) := by
  have eq : g + a • Matrix.vecMulVec p p =
      g * (1 + a • Matrix.vecMulVec (g⁻¹ *ᵥ p) p) := by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_vecMulVec,lower_inverse hg p]
  rw [eq,Matrix.det_mul,determinant_rank_one]

theorem graph_determinant {g : TensorField} (l f : SpatialPoint → ℝ) {x : SpatialPoint}
    (hg : (g x).PosDef) :
    (metric g l f x).det = (g x).det * denominator g l f x :=
  determinant_update hg (differential f x) ((l x)^2)

theorem graph_density {g : TensorField} (l f : SpatialPoint → ℝ) {x : SpatialPoint}
    (hg : (g x).PosDef) :
    Real.sqrt (metric g l f x).det = Real.sqrt (g x).det * weight g l f x := by
  rw [graph_determinant l f hg,Real.sqrt_mul hg.det_pos.le]
  rfl

end JSPPenrose.Deformation
