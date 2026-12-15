import JSPPenrose.OddResponseGraph

/-! Odd extension keeps the scaled solution continuous at every point of the flat face and gives a normalized weak graph. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open NeumannReflection ViscousJangReflection ManifoldMixedGraph.ArtificialDirichlet

theorem odd_continuousOn_ball {n : SpatialIndex} {r : ℝ} {v : SpatialPoint → ℝ}
    (hc : ContinuousOn v (ball 0 r)) (hz : ∀ x ∈ ball (0:SpatialPoint) r, x n = 0 → v x = 0) :
    ContinuousOn (signedExtension n (-1) v) (ball 0 r) := by
  have hr : MapsTo (reflection n) (ball (0:SpatialPoint) r) (ball 0 r) := by
    intro x hx
    simpa only [mem_ball,dist_zero_right,(reflection n).norm_map] using hx
  have hs : ContinuousOn (fun x => (-1:ℝ) * v (reflection n x)) (ball (0:SpatialPoint) r) :=
    continuousOn_const.mul (hc.comp (reflection n).continuous.continuousOn hr)
  apply ContinuousOn.if (p := fun x : SpatialPoint => 0 ≤ x n) _
    (hc.mono inter_subset_left) (hs.mono inter_subset_left)
  intro x hx
  have he : (0:ℝ) = x n := frontier_le_subset_eq continuous_const (PiLp.continuous_apply 2 _ n) hx.2
  have fixed : reflection n x = x := by
    ext j
    by_cases hj : j = n
    · rw [hj,reflection_apply_normal,← he,neg_zero]
    · simp [reflection_apply,reflectionSign,hj]
  simp only [fixed,hz x hx.1 he.symm,mul_zero]

theorem UpperResponseGraph.scaled {n : SpatialIndex} {R r : ℝ} {u g : SpatialPoint → ℝ}
    {A : TensorField} (sol : UpperResponseGraph n R r u A g) (hr : r ≤ R)
    {ell M : ℝ} {K L α : ℝ≥0} (ha : 0 < α)
    (mat : ChartMatrixBounds (openUpperHalfBall n 0 r) A ell M K α)
    (both : ChartMatrixBounds (ball 0 r) (reflectedMatrix n A) ell M L α)
    (t H : ℝ) (reg : ContDiffOn ℝ 1 (fun x => t * u x) (openUpperHalfBall n 0 r))
    (hc : ContinuousOn (fun x => t * u x) (ball 0 r))
    (hz : ∀ x ∈ ball (0:SpatialPoint) r, x n = 0 → t * u x = 0)
    (bd : ∀ x ∈ openUpperHalfBall n (0:SpatialPoint) r, ‖gradient (fun y => t * u y) x‖ ≤ H) :
    Nonempty (WeakMassGraph (ball 0 r) (fun x => t * signedExtension n (-1) u x)
      (reflectedMatrix n A) (fun x => t * signedExtension n (-1) g x) H) := by
  obtain ⟨eq,D,parity⟩ := sol.reflect hr ha mat
  have sub : openUpperHalfBall n (0:SpatialPoint) r ⊆ ball 0 r := inter_subset_left
  have slope := eq.scaled_slope isOpen_ball (isOpen_openUpperHalfBall _ _ _) sub t H
    (fun x => t * u x) reg (by
      intro x hx
      simp only [signedExtension_of_nonneg n (-1) u (le_of_lt hx.2)]) bd
  apply eq.scaled isOpen_ball both ha t _ (odd_slope_control _ D parity slope)
  apply (odd_continuousOn_ball hc hz).congr
  intro x _
  simp only [signedExtension]
  split <;> ring

end JSPPenrose.CompactFlatHessian
