import JSPPenrose.HigherJointDifferentiation

/-! One additional derivative with Hölder control for a local weak divergence equation, at every finite order. -/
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

theorem HigherHolder.truncate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : SpatialPoint → E} {m : ℕ} (a : HigherHolder n u) (h : m ≤ n) : HigherHolder m u := by
  induction h with
  | refl => exact a
  | step _ ih => exact ih a.lower

def shiftedVector (A : LinearField) (b : SpatialPoint → SpatialPoint) (f s : SpatialPoint → ℝ)
    (i : SpatialIndex) (x : SpatialPoint) : SpatialPoint :=
  dir A i x (_root_.gradient f x) + (fieldDiv b x - s x) • spatialDirection i

theorem shiftedVector_holder (ha : HigherHolder (n+1) A) (hb : HigherHolder (n+1) b)
    (hf : HigherHolder (n+1) f) (hs : HigherHolder n s) (i : SpatialIndex) :
    HigherHolder n (shiftedVector A b f s i) := by
  have ag := (ha.direction i).pair hf.gradient
  have ds := hb.divergence.pair hs
  exact (ag.pair ds).comp
    (g:=fun p : ((SpatialPoint →L[ℝ] SpatialPoint) × SpatialPoint) × (ℝ × ℝ) =>
      p.1.1 p.1.2 + (p.2.1 - p.2.2) • spatialDirection i) (by fun_prop)

theorem CenterTests.derivative (test : CenterTests A b f s)
    (ha : HigherHolder 2 A) (hb : HigherHolder 2 b)
    (hf : HigherHolder 2 f) (hs : HigherHolder 1 s) (i : SpatialIndex) :
    CenterTests A (shiftedVector A b f s i) (partialD i f) 0 := by
  obtain ⟨V,hV,eq⟩ := test.without_drift ha.lower.one hb.lower.one hf.first hs.lower
  have cf : ContDiffAt ℝ 2 f 0 := by simpa using hf.regular
  have ev : ∀ᶠ x in 𝓝 (0:SpatialPoint), x ∈ V ∧ ContDiffAt ℝ 1 A x ∧
      ContDiffAt ℝ 1 (fieldDiv b) x ∧ ContDiffAt ℝ 1 s x ∧ ContDiffAt ℝ 2 f x := by
    filter_upwards [hV,ha.first.eventually (by simp),hb.divergence.first.eventually (by simp),
      hs.first.eventually (by simp),cf.eventually (by simp)] with x a b c d e
    exact ⟨a,b,c,d,e⟩
  obtain ⟨R,hR,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ev
  let K := closedBall (0:SpatialPoint) R
  let U := ball (0:SpatialPoint) R
  have hit : U ⊆ K := ball_subset_closedBall
  have reg : ∀ x ∈ K, ContDiffAt ℝ 2 f x := fun _ hx => (sub hx).2.2.2.2
  have ca : ∀ x ∈ K, ContDiffAt ℝ 1 A x := fun _ hx => (sub hx).2.1
  have cA : ContinuousOn A K := fun _ hx => (ca _ hx).continuousAt.continuousWithinAt
  have cs : ContinuousOn (fun x => fieldDiv b x - s x) K := fun x hx =>
    ((sub hx).2.2.1.continuousAt.sub (sub hx).2.2.2.1.continuousAt).continuousWithinAt
  have cg : ContinuousOn (_root_.gradient f) K :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (fun y hy => ((reg y hy).continuousAt_fderiv (by norm_num)).continuousWithinAt)
  have cq : ContDiffOn ℝ 1 (linFlux A) (U ×ˢ (univ : Set SpatialPoint)) :=
    fun x hx => (((ca x.1 (hit hx.1)).comp x contDiffAt_fst).clm_apply contDiffAt_snd).contDiffWithinAt
  have inner := joint_differentiated_tests hR (fun x hx => reg x (hit hx))
    (linFlux A) _ cq (cs.mono hit)
    (weak_test_components (cA.clm_apply cg) (eq R hR (fun _ hx => (sub hx).1))) i
  apply inner.to_center ha.first (shiftedVector_holder ha hb hf hs i).first (hf.partial i).first
  filter_upwards [ha.first.eventually (by simp)] with x hx
  rw [linear_joint_principal A f hx,linear_joint_spatial A f i hx]
  rfl

theorem CenterTests.gain (test : CenterTests A b f s)
    (ha : HigherHolder (n+1) A) (hb : HigherHolder (n+1) b) (hf : HigherHolder (n+1) f)
    (hs : HigherHolder n s) (pos : ∀ᶠ x in 𝓝 0, PositiveFieldAt A x) :
    HigherHolder (n+2) f := by
  induction n generalizing b f s with
  | zero => exact test.second ha hb hf hs pos
  | succ k ih =>
    refine ⟨hf.first,fun i => ?_⟩
    have eq := test.derivative (ha.truncate (by omega)) (hb.truncate (by omega))
      (hf.truncate (by omega)) (hs.truncate (by omega)) i
    exact ih eq ha.lower (shiftedVector_holder ha hb hf hs i) (hf.partial i)
      (HigherHolder.smooth _ contDiffAt_const)

end JSPPenrose.FixedProfileJet.ExhaustionData
