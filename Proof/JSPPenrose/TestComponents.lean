import JSPPenrose.ClassicalJointHolder

/-! Coordinate and inner product forms of a compactly supported weak test agree. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


theorem weak_test_components {r : ℝ} {q : SpatialPoint → SpatialPoint}
    {s : SpatialPoint → ℝ} (hq : ContinuousOn q (closedBall (0:SpatialPoint) r))
    (h : ∀ φ, IsTestFn (ball (0:SpatialPoint) r) φ →
      (∫ x in ball (0:SpatialPoint) r, inner ℝ (q x) (_root_.gradient φ x)) =
        ∫ x in ball (0:SpatialPoint) r, s x * φ x)
    (φ : SpatialPoint → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (ht : tsupport φ ⊆ ball (0:SpatialPoint) r) :
    (∑ k, ∫ x, q x k * partialD k φ x) = ∫ x, s x * φ x := by
  let U := ball (0:SpatialPoint) r
  have hy (k : SpatialIndex) : IntegrableOn (fun x => q x k * partialD k φ x) U := by
    have cont : Continuous (partialD k φ) := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    exact ((((EuclideanSpace.proj k).continuous.comp_continuousOn hq).mul cont.continuousOn
      ).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have lhs (k : SpatialIndex) : (∫ x in U, q x k * partialD k φ x) = ∫ x, q x k * partialD k φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [partialD,fderiv_of_notMem_tsupport ℝ (fun h => hx (ht h))]
  have rhs : (∫ x in U, s x * φ x) = ∫ x, s x * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (ht h)),mul_zero]
  rw [← rhs,← h φ ⟨hφ,hc,ht⟩]
  simp_rw [← lhs]
  rw [← integral_finsetSum _ (fun k _ => hy k)]
  exact integral_congr_ae (Eventually.of_forall (fun x => by
    simp only [PiLp.inner_apply,Real.inner_apply,gradient_coordinate_apply,← partialD_eq_partialDerivative]))

end JSPPenrose.FixedProfileJet.ExhaustionData
