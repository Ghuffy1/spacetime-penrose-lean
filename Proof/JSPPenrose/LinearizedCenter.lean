import JSPPenrose.LinearDriftTests

/-! A weak equation for the linearized scalar yields two derivatives for that scalar when the full forcing vector has Hölder first derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


theorem linearized_center {A : LinearField} {b : SpatialPoint → SpatialPoint} {f : SpatialPoint → ℝ}
    (ha : FirstHolder A) (hb : FirstHolder b)
    (hf : ContDiffAt ℝ 1 f 0) (hg : HolderAtZero (_root_.gradient f))
    {U : Set SpatialPoint} (hu : U ∈ 𝓝 0) (hp : ∀ x ∈ U, PositiveFieldAt A x)
    (test : ∀ φ, IsTestFn U φ →
      (∫ x, inner ℝ (A x (_root_.gradient f x) - b x) (_root_.gradient φ x)) = 0) :
    ContDiffAt ℝ 2 f 0 := by
  have hs : HolderAtZero (fun x => -fieldDiv b x) :=
    hb.divergence.comp (v:=fun q : ℝ => -q) contDiffAt_id.neg
  apply linear_holder_center ha hf hg hs (eventually_of_mem hu hp)
  let V := U ∩ {x | ContDiffAt ℝ 1 b x} ∩ {x | ContDiffAt ℝ 1 A x} ∩ {x | ContDiffAt ℝ 1 f x}
  have hv : V ∈ 𝓝 (0:SpatialPoint) := inter_mem (inter_mem
    (inter_mem hu (hb.regular.eventually (by simp))) (ha.regular.eventually (by simp)))
    (hf.eventually (by simp))
  refine ⟨V,hv,?_⟩
  intro r _ sub φ hφ
  let K := closedBall (0:SpatialPoint) r
  let B := ball (0:SpatialPoint) r
  have hc : IsCompact K := isCompact_closedBall _ _
  have hit : B ⊆ K := ball_subset_closedBall
  have reg (x) (hx : x ∈ K) : ContDiffAt ℝ 1 b x := (sub hx).1.1.2
  have cb : ContinuousOn b K := fun x hx => (reg x hx).continuousAt.continuousWithinAt
  have ca : ContinuousOn A K := fun x hx =>
    (show ContDiffAt ℝ 1 A x from (sub hx).1.2).continuousAt.continuousWithinAt
  have cg : ContinuousOn (_root_.gradient f) K :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (fun x hx => ((show ContDiffAt ℝ 1 f x from (sub hx).2).continuousAt_fderiv
        one_ne_zero).continuousWithinAt)
  have dφ : Continuous (_root_.gradient φ) :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp (hφ.1.continuous_fderiv (by simp))
  have it : IntegrableOn (fun x => inner ℝ (A x (_root_.gradient f x)) (_root_.gradient φ x)) B :=
    (((ca.clm_apply cg).inner dφ.continuousOn).integrableOn_compact hc).mono_set hit
  have jt : IntegrableOn (fun x => inner ℝ (b x) (_root_.gradient φ x)) B :=
    ((cb.inner dφ.continuousOn).integrableOn_compact hc).mono_set hit
  have eq : (∫ x in B, inner ℝ (A x (_root_.gradient f x) - b x) (_root_.gradient φ x)) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact test φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans (fun _ hx => (sub (hit hx)).1.1.1)⟩
    intro x hx
    simp [_root_.gradient,fderiv_of_notMem_tsupport ℝ (fun h => hx (hφ.2.2 h))]
  simp only [inner_sub_left,integral_sub it jt] at eq
  apply (sub_eq_zero.mp eq).trans
  apply test_of_divergence isOpen_ball b (fun x => -fieldDiv b x)
    (fun x hx => (reg x (hit hx)).contDiffWithinAt) _ φ hφ
  intro x hx
  rw [neg_neg]
  exact fieldDiv_eq (reg x (hit hx))

end JSPPenrose.FixedProfileJet.ExhaustionData
