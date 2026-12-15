import JSPPenrose.ExhaustionProfileGraph
import JSPPenrose.C1JointFluxC2

/-! A local Hölder gradient estimate for classical solutions of a linear divergence equation tested in the whole space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


def HolderAtZero {E : Type*} [PseudoMetricSpace E] (f : SpatialPoint → E) : Prop :=
  ∃ s ∈ 𝓝 (0:SpatialPoint), ∃ C α : ℝ≥0, 0 < α ∧ HolderOnWith C α f s

theorem classical_divergence_holder {r : ℝ} (hr : 0 < r)
    {f : SpatialPoint → ℝ} (reg : ∀ x ∈ closedBall (0:SpatialPoint) r, ContDiffAt ℝ 1 f x)
    {a : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint} {b : SpatialPoint → SpatialPoint}
    {C D α : ℝ≥0} (hα : 0 < α)
    (ha : HolderOnWith C α a (closedBall (0:SpatialPoint) r))
    (hb : HolderOnWith D α b (closedBall (0:SpatialPoint) r))
    (symm : ∀ x ∈ ball (0:SpatialPoint) r, (a x : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (pos : ∃ m > (0:ℝ), ∀ v : SpatialPoint, m * ‖v‖^2 ≤ inner ℝ (a 0 v) v)
    (eq : ∀ φ, IsTestFn (ball (0:SpatialPoint) r) φ →
      (∫ x, inner ℝ (a x (_root_.gradient f x) - b x) (_root_.gradient φ x)) = 0) :
    HolderAtZero (_root_.gradient f) := by
  let K := closedBall (0:SpatialPoint) r
  let U := ball (0:SpatialPoint) r
  have hc : IsCompact K := isCompact_closedBall _ _
  have hgrad : ContinuousOn (_root_.gradient f) K :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (fun y hy => ((reg y hy).continuousAt_fderiv one_ne_zero).continuousWithinAt)
  let q := fun x => a x (_root_.gradient f x) - b x
  have qmem : MemLp q 2 (volume.restrict U) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet hc ball_subset_closedBall
      (((ha.continuousOn hα).clm_apply hgrad).sub (hb.continuousOn hα)) _
  have bmem : MemLp b 2 (volume.restrict U) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet hc ball_subset_closedBall (hb.continuousOn hα) _
  obtain ⟨v,hv,val,der⟩ := graph_of_C1_on_ball reg
  have qeq : (qmem.toLp q : SpatialPoint → SpatialPoint) =ᵐ[volume.restrict U]
      fun x => a x (vectorOfClasses (fun i => v i.succ) x) - bmem.toLp b x := by
    filter_upwards [qmem.coeFn_toLp,bmem.coeFn_toLp,der] with x hq hb' hd
    rw [hq,hb',hd]
  have weak := vector_flux_equation_of_whole_tests isOpen_ball.measurableSet (qmem.toLp q)
    q qmem.coeFn_toLp eq
  obtain ⟨m,hm,h⟩ := pos
  obtain ⟨V,ho,hit,_,_,c,β,hβ,hold⟩ := exists_holder_gradient_neighborhood_of_weak_divergence
    0 r 0 (mem_ball_self hr) f (fun x hx =>
      (reg x (ball_subset_closedBall hx)).continuousAt.continuousWithinAt)
    v hv val a b (qmem.toLp q) (bmem.toLp b) bmem.coeFn_toLp qeq weak symm m hm h
    C D α hα (ha.mono ball_subset_closedBall) (hb.mono ball_subset_closedBall)
  exact ⟨V,ho.mem_nhds hit,c,β,hβ,hold⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
