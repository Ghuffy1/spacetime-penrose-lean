import JSPPenrose.ConformalDelta

/-! Contraction of the quadratic correction in the coordinate Ricci tensor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.CoordinateConformal
open Set Filter Matrix WarpedGraph
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {g : CovariantTensor} {p v : CartesianPoint}

theorem change_on_slope (hv : g *ᵥ v = p) (a j : SpatialIndex) :
    innerSlope (changeTensor g p v a j) v = 2 * (delta a j * innerSlope p v) := by
  have h : ∑ b, v b * g j b = p j := by
    simpa only [mul_comm (v _) _,Matrix.mulVec,dotProduct] using congrFun hv j
  have comm (f f' : CartesianPoint) : innerSlope f f' = innerSlope f' f :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [comm]
  change (∑ b, v b * changeTensor g p v a j b) = _
  rw [right_contract,h,comm v p]
  ring

theorem mixed_quadratic (hg : g.IsSymm) (hv : g *ᵥ v = p) (i j : SpatialIndex) :
    (∑ a, ∑ b, changeTensor g p v a j b * changeTensor g p v b i a) =
      20 * p i * p j - 8 * g i j * innerSlope p v := by
  have h (a : SpatialIndex) :
      ∑ b, changeTensor g p v a j b * changeTensor g p v b i a =
        2 * (p a * changeTensor g p v a j i + changeTensor g p v a j a * p i -
          (g i a * delta a j) * (2 * innerSlope p v)) := by
    rw [left_contract g p v (changeTensor g p v a j),change_on_slope hv]
    ring
  simp only [h]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.sum_mul,left_contract,change_trace hv,sum_left,hg.apply i j]
  ring

theorem quadratic (hg : g.IsSymm) (hv : g *ᵥ v = p) (i j : SpatialIndex) :
    (∑ a, ∑ b, (changeTensor g p v a a b * changeTensor g p v b i j -
      changeTensor g p v a j b * changeTensor g p v b i a)) =
      4 * (p i * p j - g i j * innerSlope p v) := by
  have h : (∑ a, ∑ b, changeTensor g p v a a b * changeTensor g p v b i j) =
      6 * (∑ b, p b * changeTensor g p v b i j) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp_rw [change_symm hg p v _ _ b]
    rw [← Finset.sum_mul,change_trace hv,mul_assoc]
  simp only [Finset.sum_sub_distrib]
  rw [h,left_contract,mixed_quadratic hg hv]
  ring

end JSPPenrose.CoordinateConformal
