import JSPPenrose.ConformalDelta

/-! The divergence of the connection change and its trace in dimension three. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.CoordinateConformal
open Set Filter Matrix WarpedGraph
open scoped Topology ContDiff Matrix.Norms.Elementwise

def contract (g H : CovariantTensor) : ℝ := ∑ i, ∑ j, g⁻¹ i j * H i j

theorem contract_self {g : CovariantTensor} (hg : g.PosDef) : contract g g = 3 := by
  have h (i : SpatialIndex) : ∑ j, g⁻¹ i j * g i j = delta i i := by
    simp_rw [hg.isHermitian.isSymm.apply _ i]
    change (g⁻¹ * g) i i = _
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne')]
    rfl
  unfold contract
  simp_rw [h]
  exact dimension

theorem contract_slope (g : CovariantTensor) (p : CartesianPoint) :
    ∑ i, ∑ j, g⁻¹ i j * (p i * p j) = innerSlope p (g⁻¹ *ᵥ p) := by
  unfold innerSlope
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem divergence (g H : CovariantTensor) (i j : SpatialIndex) :
    ∑ a, changeTensor g (H a) (g⁻¹ *ᵥ H a) a i j =
      2 * (H i j + H j i - g i j * contract g H) := by
  have ht (u w : SpatialIndex) : ∑ a, delta a u * H a w = H u w := by
    simp [delta,Matrix.one_apply]
  unfold changeTensor
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,ht,ht]
  rfl

theorem linear {g H : CovariantTensor} (hg : g.PosDef) (hs : H.IsSymm) (i j : SpatialIndex) :
    ∑ a, (changeTensor g (H a) (g⁻¹ *ᵥ H a) a i j -
      changeTensor g (H j) (g⁻¹ *ᵥ H j) a i a) =
      -2 * H i j - 2 * g i j * contract g H := by
  rw [Finset.sum_sub_distrib,divergence,change_trace (lower_inverse hg _),hs.apply i j]
  ring

theorem scalar (g H : CovariantTensor) (p : CartesianPoint) (r : SpatialIndex → SpatialIndex → ℝ)
    (hg : g.PosDef) :
    ∑ i, ∑ j, g⁻¹ i j * (r i j + (-2 * H i j - 2 * g i j * contract g H)
      + 4 * (p i * p j - g i j * innerSlope p (g⁻¹ *ᵥ p))) =
    (∑ i, ∑ j, g⁻¹ i j * r i j) - 8 * contract g H - 8 * innerSlope p (g⁻¹ *ᵥ p) := by
  let L := contract g H
  let B := innerSlope p (g⁻¹ *ᵥ p)
  have id (i j : SpatialIndex) :
      g⁻¹ i j * (r i j + (-2 * H i j - 2 * g i j * contract g H)
        + 4 * (p i * p j - g i j * innerSlope p (g⁻¹ *ᵥ p))) =
        g⁻¹ i j * r i j - 2 * (g⁻¹ i j * H i j) + 4 * (g⁻¹ i j * (p i * p j)) -
          (g⁻¹ i j * g i j) * (2 * L + 4 * B) := by
    unfold L B
    ring
  have eq : (∑ i, ∑ j, g⁻¹ i j * g i j) = 3 := contract_self hg
  simp only [id,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  rw [eq,contract_slope]
  unfold L B contract
  ring

end JSPPenrose.CoordinateConformal
