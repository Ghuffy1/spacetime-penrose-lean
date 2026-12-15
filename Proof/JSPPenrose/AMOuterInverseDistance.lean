import JSPPenrose.AMOuterResidual

/-! Distance bounds of orthogonal frame coordinates in the ambient cylinder. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff

namespace Inverse
variable {f g : Field} {x p z y : SpatialPoint} {L : Plane} {a b r R C : ℝ}
    {U : Set SpatialPoint}

theorem line_bound {v : V₁} (hv : d₁ v v ≤ 1) (p : SpatialPoint) :
    |line v p| ≤ ‖p‖ := by
  let y : V₁ := fun i => p i
  have he : d₁ y y = ‖p‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [d₁,y,Real.norm_eq_abs,sq_abs,← sq]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,← he]
  exact (d₁_cs v y).trans (mul_le_of_le_one_left (d₁_nonneg _) hv)

theorem column_bound (L : Plane) (k : I) :
    d₁ (fun i => L.U i k) (fun i => L.U i k) ≤ 1 := by
  unfold d₁
  rw [L.dual]
  simp only [eye,if_true]
  exact sub_le_self _ (mul_self_nonneg _)

theorem actual_time_bound (L : Plane) (p : SpatialPoint) (b : ℝ) :
    |line L.v p + L.a*b| ≤ ‖p‖ + |b| := by
  have hv : d₁ L.v L.v ≤ 1 := by linarith [L.vert,sq_nonneg L.a]
  have ha : |L.a| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]; linarith [L.unit,d₁_nonneg L.n]
  refine (abs_add_le _ _).trans (add_le_add (line_bound hv p) ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ha

theorem spatial_bound (L : Plane) (x p : SpatialPoint) (b : ℝ) :
    dist (affineMap x 1 L (p,b)) x ≤ 3 * (‖p‖ + |b|) := by
  have h (k : I) : |affineMap x 1 L (p,b) k - x k| ≤ ‖p‖ + |b| := by
    have hn : |L.n k| ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rw [sq_abs]
      linarith [d₁_entry L.n k,L.unit,sq_nonneg L.a]
    simp only [affineMap,vec,one_mul,add_sub_cancel_left]
    refine (abs_add_le _ _).trans (add_le_add (line_bound (column_bound L k) p) ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hn
  apply le_of_sq_le_sq _ (by positivity)
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply,Real.norm_eq_abs]
  have hq := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (h i) 2)
  refine hq.trans ?_
  simp only [Finset.sum_const, Finset.card_univ, I, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  nlinarith [sq_nonneg (‖p‖+|b|)]

end Inverse

end JSPPenrose.AMOuter.Curvature
