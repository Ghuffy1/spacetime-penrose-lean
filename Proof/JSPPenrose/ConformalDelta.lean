import JSPPenrose.WarpedGraphScalarIdentity

/-! Algebra of the difference of the two Levi-Civita connections for a logarithmic conformal factor in three dimensions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.CoordinateConformal
open Set Filter Matrix WarpedGraph
open scoped Topology ContDiff Matrix.Norms.Elementwise

def delta (a b : SpatialIndex) : ℝ := (1 : CovariantTensor) a b

def changeTensor (g : CovariantTensor) (p v : CartesianPoint)
    (a i j : SpatialIndex) : ℝ :=
  2 * (delta a i * p j + delta a j * p i - g i j * v a)

def innerSlope (p v : CartesianPoint) : ℝ := ∑ i, p i * v i

theorem sum_left (f : CartesianPoint) (i : SpatialIndex) :
    ∑ a, f a * delta a i = f i := by
  simp [delta,Matrix.one_apply]

theorem sum_right (f : CartesianPoint) (i : SpatialIndex) :
    ∑ a, f a * delta i a = f i := by
  simp [delta,Matrix.one_apply]

theorem dimension : ∑ a, delta a a = 3 := by
  simp [delta,SpatialIndex]

theorem lower_inverse {g : CovariantTensor} (hg : g.PosDef) (p : CartesianPoint) :
    g *ᵥ (g⁻¹ *ᵥ p) = p := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv g (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
    Matrix.one_mulVec]

theorem left_contract (g : CovariantTensor) (p v f : CartesianPoint) (i j : SpatialIndex) :
    ∑ a, f a * changeTensor g p v a i j =
      2 * (f i * p j + f j * p i - g i j * innerSlope f v) := by
  calc
    _ = ∑ a, 2 * (f a * delta a i * p j + f a * delta a j * p i - g i j * (f a * v a)) := by
      apply Finset.sum_congr rfl
      intro a _
      unfold changeTensor
      ring
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
        ← Finset.sum_mul,← Finset.mul_sum,sum_left,sum_left]
      rfl

theorem right_contract (g : CovariantTensor) (p v f : CartesianPoint) (a i : SpatialIndex) :
    ∑ b, f b * changeTensor g p v a i b =
      2 * (delta a i * innerSlope f p + f a * p i - (∑ b, f b * g i b) * v a) := by
  calc
    _ = ∑ b, 2 * (delta a i * (f b * p b) + f b * delta a b * p i - f b * g i b * v a) := by
      apply Finset.sum_congr rfl
      intro b _
      unfold changeTensor
      ring
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
        ← Finset.sum_mul,← Finset.sum_mul,sum_right]
      rfl

theorem change_symm {g : CovariantTensor} (hg : g.IsSymm) (p v : CartesianPoint)
    (a i j : SpatialIndex) :
    changeTensor g p v a i j = changeTensor g p v a j i := by
  unfold changeTensor
  rw [hg.apply i j,add_comm]

theorem change_trace {g : CovariantTensor} {p v : CartesianPoint} (hv : g *ᵥ v = p)
    (i : SpatialIndex) :
    ∑ a, changeTensor g p v a i a = 6*p i := by
  have hx : ∑ a, g i a * v a = p i := congrFun hv i
  have hy : ∑ a, delta a i * p a = p i := by
    simpa only [mul_comm (delta _ _) _] using sum_left p i
  simp only [changeTensor,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [hy,← Finset.sum_mul,dimension,hx]
  ring

end JSPPenrose.CoordinateConformal
