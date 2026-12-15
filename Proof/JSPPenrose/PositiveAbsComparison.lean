import JSPPenrose.EllipticMaximum
import JSPPenrose.QuadraticRadiusHessian

/-! Comparison with nonnegative supersolutions on closed balls for an operator with strictly positive zeroth-order coefficient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.EndBarrier
open Set Filter Metric Elliptic
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable (A : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (b : SpatialPoint → SpatialPoint)
  (c : SpatialPoint → ℝ)

def GoodAt (x : SpatialPoint) : Prop :=
  (A x : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric ∧
    (∀ v, 0 ≤ ⟪A x v,v⟫) ∧ 0 < c x

theorem le_on_ball {x : SpatialPoint} {r : ℝ} {f v : SpatialPoint → ℝ}
    (hc : ContinuousOn f (closedBall x r)) (hv : ContinuousOn v (closedBall x r))
    (hl : ∀ y ∈ ball x r, v y < f y → GoodAt A c y ∧
      ContDiffAt ℝ 2 f y ∧ ContDiffAt ℝ 2 v y ∧
      nondivOperator A b c f y ≤ nondivOperator A b c v y)
    (hbd : ∀ y ∈ sphere x r, f y ≤ v y) :
    ∀ y ∈ closedBall x r, f y ≤ v y := by
  intro y hy
  by_contra! h
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall x r).exists_isMaxOn ⟨y,hy⟩ (hc.sub hv)
  have high : 0 < f z - v z := (sub_pos.mpr h).trans_le (hm hy)
  have inside : z ∈ ball x r := by
    rcases (mem_closedBall.mp hz).lt_or_eq with hz'|hz'
    · exact mem_ball.mpr hz'
    exact (not_le.mpr (sub_pos.mp high) (hbd z (mem_sphere.mpr hz'))).elim
  obtain ⟨⟨symm,pos,cp⟩,hf,hv',op⟩ := hl z inside (sub_pos.mp high)
  have m : IsLocalMax (fun u => f u - v u) z :=
    hm.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds inside) ball_subset_closedBall)
  have s := le_nondivOperator_of_isLocalMax (b:=b) (c:=c) symm pos (hf.sub hv') m
  rw [nondivOperator_sub A b c hf hv'] at s
  exact (mul_pos cp high).not_ge (s.trans (sub_nonpos.mpr op))

def Upper (v : SpatialPoint → ℝ) (z : SpatialPoint) : Prop :=
  ContDiffAt ℝ 2 v z ∧ 0 ≤ nondivOperator A b c v z

theorem upper_add {f g : SpatialPoint → ℝ} {z : SpatialPoint}
    (hf : Upper A b c f z) (hg : Upper A b c g z) :
    Upper A b c (fun y => f y + g y) z := by
  have h := nondivOperator_add_smul A b c hf.1 hg.1 1
  simp only [one_mul] at h
  exact ⟨hf.1.add hg.1,h.symm ▸ add_nonneg hf.2 hg.2⟩

theorem upper_mul {f : SpatialPoint → ℝ} {z : SpatialPoint} {k : ℝ}
    (hk : 0 ≤ k) (hf : Upper A b c f z) :
    Upper A b c (fun y => k * f y) z := by
  have h := nondivOperator_add_smul A b c (contDiffAt_const (c:=(0:ℝ))) hf.1 k
  simp only [nondivOperator_const,mul_zero,zero_add] at h
  refine ⟨contDiffAt_const.mul hf.1,?_⟩
  rw [h]
  exact mul_nonneg hk hf.2

theorem upper_sum {ι : Type*} (s : Finset ι) {f : ι → SpatialPoint → ℝ} {z : SpatialPoint}
    (hf : ∀ i, Upper A b c (f i) z) :
    Upper A b c (fun y => ∑ i ∈ s, f i y) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contDiffAt_const,by rw [nondivOperator_const,mul_zero]⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact upper_add A b c (hf i) ih

end JSPPenrose.FixedProfileJet.EndBarrier
