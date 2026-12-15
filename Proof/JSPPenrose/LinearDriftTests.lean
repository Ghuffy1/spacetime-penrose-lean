import JSPPenrose.LinearHolderCenter

/-! Moving a differentiable drift to the scalar source preserves the local weak equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


def fieldDiv (b : SpatialPoint → SpatialPoint) (x : SpatialPoint) :=
  ∑ i, dir b i x i

theorem FirstHolder.divergence {b : SpatialPoint → SpatialPoint} (h : FirstHolder b) :
    HolderAtZero (fieldDiv b) :=
  holder_sum Finset.univ (f:=fun i x => dir b i x i) (fun i => (h.holder i).component i)

theorem fieldDiv_eq {b : SpatialPoint → SpatialPoint} {x : SpatialPoint}
    (h : ContDiffAt ℝ 1 b x) :
    (∑ i, partialDerivative i (fun y => b y i) x) = fieldDiv b x := by
  apply Finset.sum_congr rfl
  intro i _
  let p : SpatialPoint →L[ℝ] ℝ := EuclideanSpace.proj i
  exact congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (spatialDirection i))
    (p.hasFDerivAt.comp x (h.differentiableAt one_ne_zero).hasFDerivAt).fderiv

theorem remove_drift {A : LinearField} {f s : SpatialPoint → ℝ}
    {b : SpatialPoint → SpatialPoint} {r : ℝ}
    (hb : ∀ x ∈ closedBall (0:SpatialPoint) r, ContDiffAt ℝ 1 b x)
    (hd : ContinuousOn (fieldDiv b) (closedBall 0 r))
    (hs : ContinuousOn s (closedBall 0 r))
    (ha : ContinuousOn A (closedBall 0 r))
    (hg : ContinuousOn (_root_.gradient f) (closedBall 0 r))
    (test : ∀ φ, IsTestFn (ball (0:SpatialPoint) r) φ →
      (∑ i, ∫ x in ball (0:SpatialPoint) r, (A x (_root_.gradient f x) + b x) i *
        partialDerivative i φ x) = ∫ x in ball (0:SpatialPoint) r, -s x * φ x) :
    LinearTests A f (fun x => fieldDiv b x - s x) r := by
  intro φ hφ
  let K := closedBall (0:SpatialPoint) r
  let U := ball (0:SpatialPoint) r
  have hc : IsCompact K := isCompact_closedBall _ _
  have sub : U ⊆ K := ball_subset_closedBall
  have cb : ContinuousOn b K := fun x hx => (hb x hx).continuousAt.continuousWithinAt
  have dφ : Continuous (_root_.gradient φ) :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp (hφ.1.continuous_fderiv (by simp))
  let a := fun x => A x (_root_.gradient f x)
  have ca : ContinuousOn a K := ha.clm_apply hg
  have hterm (i : SpatialIndex) : IntegrableOn
      (fun x => (a x + b x) i * partialDerivative i φ x) U := by
    have cont : Continuous (partialDerivative i φ) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact ((((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp_continuousOn (ca.add cb)).mul
      cont.continuousOn).integrableOn_compact hc).mono_set sub
  have weak : (∫ x in U, inner ℝ (a x + b x) (_root_.gradient φ x)) =
      ∫ x in U, -s x * φ x := by
    refine Eq.trans ?_ (test φ hφ)
    rw [← integral_finsetSum _ (fun i _ => hterm i)]
    exact integral_congr_ae (Eventually.of_forall (fun x => by
      simp only [a,PiLp.inner_apply,Real.inner_apply,gradient_coordinate_apply]))
  have drift := test_of_divergence (U:=U) isOpen_ball b (fun x => -fieldDiv b x)
    (fun x hx => (hb x (sub hx)).contDiffWithinAt)
    (fun x hx => by
      rw [neg_neg]
      exact fieldDiv_eq (hb x (sub hx))) φ hφ
  have it : IntegrableOn (fun x => inner ℝ (a x) (_root_.gradient φ x)) U :=
    ((ca.inner dφ.continuousOn).integrableOn_compact hc).mono_set sub
  have jt : IntegrableOn (fun x => inner ℝ (b x) (_root_.gradient φ x)) U :=
    ((cb.inner dφ.continuousOn).integrableOn_compact hc).mono_set sub
  have i₁ : IntegrableOn (fun x => fieldDiv b x * φ x) U :=
    ((hd.mul hφ.1.continuous.continuousOn).integrableOn_compact hc).mono_set sub
  have i₂ : IntegrableOn (fun x => s x * φ x) U :=
    ((hs.mul hφ.1.continuous.continuousOn).integrableOn_compact hc).mono_set sub
  simp only [inner_add_left,integral_add it jt,neg_mul,integral_neg] at weak drift
  simp only [sub_mul]
  change (∫ x in U, inner ℝ (a x) (_root_.gradient φ x)) = ∫ x in U, fieldDiv b x * φ x - s x * φ x
  rw [integral_sub i₁ i₂,sub_eq_add_neg,add_comm]
  rw [drift,← sub_eq_add_neg] at weak
  exact sub_eq_iff_eq_add.mp weak

end JSPPenrose.FixedProfileJet.ExhaustionData
