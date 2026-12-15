import JSPPenrose.ExtendChartMatrix

/-! Orthogonal reflection transports uniform matrix estimates. Mixed normal entries vanish on the face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open NeumannReflection ViscousJangReflection

theorem ChartMatrixBounds.entry_holder {U : Set SpatialPoint} {A : TensorField}
    {ell M : ℝ} {K α : ℝ≥0} (mat : ChartMatrixBounds U A ell M K α)
    (i j : SpatialIndex) : HolderOnWith K α (fun x => A x i j) U := by
  intro x hx y hy
  have he := chart_entry_abs (A x - A y) i j
  have hh : Elliptic.matrixCLM (A x - A y) =
      Elliptic.matrixCLM (A x) - Elliptic.matrixCLM (A y) :=
    map_sub (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)) _ _
  rw [hh] at he
  apply le_trans _ (mat.holder x hx y hy)
  rw [edist_dist,edist_dist,Real.dist_eq,dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal he

theorem ChartMatrixBounds.reflect {n : SpatialIndex} {r : ℝ} {A : TensorField}
    {ell M : ℝ} {K α : ℝ≥0}
    (mat : ChartMatrixBounds (closedBall (0:SpatialPoint) r ∩ closedUpperHalfSpace n) A ell M K α)
    (mixed : ∀ i j : SpatialIndex, ¬(i = n ↔ j = n) →
      ∀ x ∈ closedBall (0:SpatialPoint) r, x n = 0 → A x i j = 0) :
    ChartMatrixBounds (ball 0 r) (reflectedMatrix n A) ell M (6*K) α := by
  let G := reflectedMatrix n A
  let V := closedBall (0:SpatialPoint) r ∩ closedUpperHalfSpace n
  have ref (x : SpatialPoint) (hx : x ∈ ball (0:SpatialPoint) r) (hn : ¬ 0 ≤ x n) :
      reflection n x ∈ V := by
    refine ⟨ball_subset_closedBall ?_,?_⟩
    · simpa only [mem_ball,dist_zero_right,(reflection n).norm_map] using hx
    · change 0 ≤ reflection n x n
      rw [reflection_apply_normal];exact neg_nonneg.mpr (le_of_not_ge hn)
  have norm (x : SpatialPoint) (hx : x ∈ ball (0:SpatialPoint) r) :
      ‖Elliptic.matrixCLM (G x)‖ ≤ M := by
    unfold G
    rw [← reflectedCoefficient_eq_matrix,reflectedCoefficient]
    split
    · next hn => exact mat.norm x ⟨ball_subset_closedBall hx,hn⟩
    · next hn => exact (norm_conjugateCoefficient_le n _).trans (mat.norm _ (ref x hx hn))
  refine ⟨fun x hx i j => (chart_entry_abs _ i j).trans (norm x hx),?_,norm,?_,?_⟩
  · intro x hx
    rw [← reflectedCoefficient_eq_matrix,reflectedCoefficient]
    split
    · next hn => exact mat.coercive x ⟨ball_subset_closedBall hx,hn⟩
    · next hn => exact conjugateCoefficient_coercive n _ ell (mat.coercive _ (ref x hx hn))
  · intro x hx
    rw [← reflectedCoefficient_eq_matrix,reflectedCoefficient]
    split
    · next hn => exact mat.symmetric x ⟨ball_subset_closedBall hx,hn⟩
    · next hn => exact conjugateCoefficient_symmetric n _ (mat.symmetric _ (ref x hx hn))
  · exact (reflectedMatrix_operator_holderOn_closedBall n 0 (by simp) r A
      mat.entry_holder mixed).mono ball_subset_closedBall

end JSPPenrose.CompactFlatHessian
