import JSPPenrose.ExhaustionMovingIntegral

/-! Construct the local Sobolev graph of the limiting scalar and the required Hölder representative of a prescribed gradient. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes CoupledWarp


open CompactFlatHessian EllipticPdes.Embedding

theorem graph_of_C1_on_ball {f : SpatialPoint → ℝ} {R : ℝ}
    (reg : ∀ x ∈ closedBall (0:SpatialPoint) R, ContDiffAt ℝ 1 f x) :
    let U := ball (0:SpatialPoint) R
    ∃ v : H1amb U, v ∈ W12 U ∧
      (v 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict U] f ∧
      (vectorOfClasses (fun i => v i.succ) : SpatialPoint → SpatialPoint) =ᵐ[volume.restrict U]
        _root_.gradient f := by
  intro U
  have val : MemLp f 2 (volume.restrict U) := WeakRegularizedSource.memLp_of_continuousOn_compact
    isOpen_ball.measurableSet (isCompact_closedBall _ _) ball_subset_closedBall
    (fun x hx => (reg x hx).continuousAt.continuousWithinAt) _
  let d := fun i : SpatialIndex => partialD i f
  have der (i) : MemLp (d i) 2 (volume.restrict U) := WeakRegularizedSource.memLp_of_continuousOn_compact
    isOpen_ball.measurableSet (isCompact_closedBall _ _) ball_subset_closedBall
    (fun x hx => (((reg x hx).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt) _
  have weak : HasWeakGradOn U f d := fun φ hφ hc hs i =>
    setIntegral_mul_partialD_eq_neg isOpen_ball
      (fun x hx => (reg x (ball_subset_closedBall hx)).contDiffWithinAt) hφ hc hs i
  let v : H1amb U := WithLp.toLp 2 (Fin.cons (val.toLp f) fun i => (der i).toLp (d i))
  refine ⟨v,EllipticPdes.Extension.mem_W12_of_hasWeakGradOn val der weak,val.coeFn_toLp,?_⟩
  have ae (i : SpatialIndex) : (v i.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict U] d i :=
    (der i).coeFn_toLp
  filter_upwards [vectorOfClasses_ae (fun i => v i.succ),ae_all_iff.mpr ae] with x hx h
  rw [hx]
  ext i
  exact (h i).trans (gradient_coordinate_apply f x i).symm

theorem JetConvergence.holder {f : ℕ → SpatialPoint → ℝ} {g : SpatialPoint → ℝ}
    {r R : ℝ} (h : JetConvergence f g R) (hr : r < R) :
    ∃ K α : ℝ≥0, 0 < α ∧ HolderOnWith K α (_root_.gradient g) (closedBall (0:SpatialPoint) r) := by
  obtain ⟨a,ha,_,H,hH,bd,_⟩ := h.modulus
  refine ⟨Real.toNNReal H,⟨a,ha.le⟩,ha,holderOnWith_of_real_distance_bound H hH _ ?_⟩
  intro x hx y hy
  rw [dist_eq_norm,norm_gradient_sub_eq_norm_fderiv_sub]
  exact bd x (closedBall_subset_ball hr hx) y (closedBall_subset_ball hr hy)

end JSPPenrose.FixedProfileJet.ExhaustionData
