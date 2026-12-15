import JSPPenrose.ConformalDelta

/-! Covariant differentiation of the algebraic correction and the mixed terms in the Ricci contraction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.CoordinateConformal
open Set Filter Matrix WarpedGraph
open scoped Topology ContDiff Matrix.Norms.Elementwise

abbrev Connection := SpatialIndex → SpatialIndex → SpatialIndex → ℝ

def connectionAction (Γ T : Connection) (k a i j : SpatialIndex) : ℝ :=
  ∑ b, (Γ a k b * T b i j - Γ b k i * T a b j - Γ b k j * T a i b)

theorem derivative_algebra (Γ : Connection) (g : CovariantTensor) (hg : g.IsSymm)
    (p v q w : CartesianPoint) (k a i j : SpatialIndex) :
    2 * (delta a i * q j + delta a j * q i -
      (((∑ b, Γ b k i * g b j) + (∑ b, Γ b k j * g i b)) * v a + g i j * w a)) +
      connectionAction Γ (changeTensor g p v) k a i j =
    changeTensor g (fun l => q l - ∑ b, Γ b k l * p b)
      (fun l => w l + ∑ b, Γ l k b * v b) a i j := by
  have t : ∑ b, Γ b k i * changeTensor g p v a b j =
      2 * (delta a j * innerSlope (fun b => Γ b k i) p + Γ a k i * p j -
        (∑ b, Γ b k i * g b j) * v a) := by
    simp_rw [change_symm hg p v a _ j,hg.apply j _]
    exact right_contract g p v (fun b => Γ b k i) a j
  unfold connectionAction
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,left_contract g p v (Γ a k) i j,
    t,right_contract g p v (fun b => Γ b k j) a i]
  unfold innerSlope changeTensor
  ring

theorem ricci_action (Γ T : Connection)
    (hΓ : ∀ a i j, Γ a i j = Γ a j i) (hT : ∀ a i j, T a i j = T a j i)
    (i j : SpatialIndex) :
    (∑ a, (connectionAction Γ T a a i j - connectionAction Γ T j a i a)) =
      ∑ a, ∑ b, (Γ a a b * T b i j + T a a b * Γ b i j - Γ a j b * T b i a -
        T a j b * Γ b i a) := by
  have first (a b : SpatialIndex) :
      (Γ a a b * T b i j - Γ b a i * T a b j - Γ b a j * T a i b) -
      (Γ a j b * T b i a - Γ b j i * T a b a - Γ b j a * T a i b) =
      Γ a a b * T b i j + T a a b * Γ b i j - Γ a j b * T b i a - T a j b * Γ b i a := by
    rw [hΓ b a j,hΓ b a i,hT a b j,hΓ b j i,hT a b a]
    ring
  apply Finset.sum_congr rfl
  intro a _
  unfold connectionAction
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => first a b

end JSPPenrose.CoordinateConformal
