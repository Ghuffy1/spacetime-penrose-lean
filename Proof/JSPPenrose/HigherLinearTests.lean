import JSPPenrose.HigherHolderScalar
import JSPPenrose.LinearClassicalHolder

/-! Local scalar divergence equations and their homogeneous weak form. All tests are taken inside the chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


variable {A : LinearField} {f s : SpatialPoint → ℝ} {b : SpatialPoint → SpatialPoint} {n : ℕ}

def CenterTests (A : LinearField) (b : SpatialPoint → SpatialPoint)
    (f s : SpatialPoint → ℝ) : Prop :=
  ∃ V ∈ 𝓝 (0:SpatialPoint), ∀ r > (0:ℝ), closedBall (0:SpatialPoint) r ⊆ V → ∀ φ,
    IsTestFn (ball (0:SpatialPoint) r) φ →
    (∑ i, ∫ x in ball (0:SpatialPoint) r, (A x (_root_.gradient f x) + b x) i *
      partialDerivative i φ x) = ∫ x in ball (0:SpatialPoint) r, -s x * φ x

def InnerTests (q : SpatialPoint → SpatialPoint) : Prop :=
  ∃ V ∈ 𝓝 (0:SpatialPoint), ∀ φ, IsTestFn V φ →
    (∫ x, inner ℝ (q x) (_root_.gradient φ x)) = 0

theorem InnerTests.to_center {q : SpatialPoint → SpatialPoint} (test : InnerTests q)
    (ha : ContDiffAt ℝ 1 A 0) (hb : ContDiffAt ℝ 1 b 0) (hf : ContDiffAt ℝ 1 f 0)
    (agree : (fun x => A x (_root_.gradient f x) + b x) =ᶠ[𝓝 0] q) :
    CenterTests A b f 0 := by
  obtain ⟨V,hV,test⟩ := test
  have ev : ∀ᶠ x in 𝓝 (0:SpatialPoint), x ∈ V ∧ A x (_root_.gradient f x) + b x = q x ∧
      ContDiffAt ℝ 1 A x ∧ ContDiffAt ℝ 1 b x ∧ ContDiffAt ℝ 1 f x := by
    filter_upwards [hV,agree,ha.eventually (by simp),hb.eventually (by simp),
      hf.eventually (by simp)] with x u v w z g
    exact ⟨u,v,w,z,g⟩
  refine ⟨_,ev,?_⟩
  intro r _ sub φ hφ
  let K := closedBall (0:SpatialPoint) r
  let U := ball (0:SpatialPoint) r
  have hit : U ⊆ K := ball_subset_closedBall
  have ca : ContinuousOn A K := fun _ hx => (sub hx).2.2.1.continuousAt.continuousWithinAt
  have cb : ContinuousOn b K := fun _ hx => (sub hx).2.2.2.1.continuousAt.continuousWithinAt
  have cg : ContinuousOn (_root_.gradient f) K :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (fun _ hx => ((sub hx).2.2.2.2.continuousAt_fderiv one_ne_zero).continuousWithinAt)
  let w := fun x => A x (_root_.gradient f x) + b x
  have cw : ContinuousOn w K := (ca.clm_apply cg).add cb
  have hterm (i : SpatialIndex) : IntegrableOn
      (fun x => w x i * partialDerivative i φ x) U := by
    have cont : Continuous (partialDerivative i φ) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact ((((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp_continuousOn cw).mul
      cont.continuousOn).integrableOn_compact (isCompact_closedBall _ _)).mono_set hit
  have weak : (∫ x in U, inner ℝ (q x) (_root_.gradient φ x)) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact test φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans (fun _ hx => (sub (hit hx)).1)⟩
    intro x hx
    simp [_root_.gradient,fderiv_of_notMem_tsupport ℝ (fun h => hx (hφ.2.2 h))]
  simp only [Pi.zero_apply,neg_zero,zero_mul,integral_zero]
  rw [← weak,← integral_finsetSum _ (fun i _ => hterm i)]
  apply setIntegral_congr_fun isOpen_ball.measurableSet
  intro x hx
  dsimp only
  rw [← (sub (hit hx)).2.1]
  simp only [w,PiLp.inner_apply,Real.inner_apply,gradient_coordinate_apply]

theorem CenterTests.without_drift (ht : CenterTests A b f s)
    (ha : FirstHolder A) (hb : FirstHolder b) (hf : ContDiffAt ℝ 1 f 0)
    (hs : HolderAtZero s) :
    ∃ V ∈ 𝓝 (0:SpatialPoint), ∀ r > (0:ℝ), closedBall (0:SpatialPoint) r ⊆ V →
      LinearTests A f (fun x => fieldDiv b x - s x) r := by
  obtain ⟨V,hV,test⟩ := ht
  obtain ⟨D,hD,_,_,hβ,bd⟩ := hb.divergence
  obtain ⟨T,hT,_,_,hγ,bt⟩ := hs
  have ev : ∀ᶠ x in 𝓝 (0:SpatialPoint), x ∈ V ∧ x ∈ D ∧ x ∈ T ∧
      ContDiffAt ℝ 1 b x ∧ ContDiffAt ℝ 1 A x ∧ ContDiffAt ℝ 1 f x := by
    filter_upwards [hV,hD,hT,hb.regular.eventually (by simp),
      ha.regular.eventually (by simp),hf.eventually (by simp)] with x a b c d e j
    exact ⟨a,b,c,d,e,j⟩
  refine ⟨_,ev,?_⟩
  intro r hr sub
  exact remove_drift (fun _ hx => (sub hx).2.2.2.1)
    ((bd.continuousOn hβ).mono (fun _ hx => (sub hx).2.1))
    ((bt.continuousOn hγ).mono (fun _ hx => (sub hx).2.2.1))
    (fun _ hx => (sub hx).2.2.2.2.1.continuousAt.continuousWithinAt)
    ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (fun _ hx => ((sub hx).2.2.2.2.2.continuousAt_fderiv one_ne_zero).continuousWithinAt))
    (test r hr (fun _ hx => (sub hx).1))

theorem CenterTests.second (test : CenterTests A b f s)
    (ha : HigherHolder 1 A) (hb : HigherHolder 1 b) (hf : HigherHolder 1 f)
    (hs : HigherHolder 0 s) (pos : ∀ᶠ x in 𝓝 0, PositiveFieldAt A x) :
    HigherHolder 2 f := by
  have cf := linear_holder_center ha.one hf.first hf.gradient
    (hb.one.divergence.sub hs) pos (test.without_drift ha.one hb.one hf.first hs)
  obtain ⟨V,hV,eq⟩ := test
  exact higherHolder_two cf (linear_classical_holder ha.one hb.one cf hs (inter_mem hV pos)
    (fun _ hx => hx.2) (fun r hr sub => eq r hr (sub.trans inter_subset_left)))

end JSPPenrose.FixedProfileJet.ExhaustionData
