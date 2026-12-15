import JSPPenrose.LinearDriftTests

/-! Interior Hölder control for the second derivatives of a classical linear divergence solution with drift. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


theorem linear_classical_holder {A : LinearField} {b : SpatialPoint → SpatialPoint}
    {f s : SpatialPoint → ℝ} (ha : FirstHolder A) (hb : FirstHolder b)
    (hf : ContDiffAt ℝ 2 f 0) (hs : HolderAtZero s)
    {V : Set SpatialPoint} (hv : V ∈ 𝓝 0) (hp : ∀ x ∈ V, PositiveFieldAt A x)
    (test : ∀ r > (0:ℝ), closedBall (0:SpatialPoint) r ⊆ V → ∀ φ,
      IsTestFn (ball (0:SpatialPoint) r) φ →
      (∑ i, ∫ x in ball (0:SpatialPoint) r, (A x (_root_.gradient f x) + b x) i *
        partialDerivative i φ x) = ∫ x in ball (0:SpatialPoint) r, -s x * φ x) (i : SpatialIndex) :
    HolderAtZero (_root_.gradient (partialD i f)) := by
  let S := fun x => fieldDiv b x - s x
  have hg : ContDiffAt ℝ 1 (_root_.gradient f) 0 :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.contDiff.contDiffAt.comp 0
      (hf.fderiv_right (m:=1) (by norm_num))
  obtain ⟨W,hW,C,α,hα,pr,fo⟩ := linear_joint_holder ha (hb.divergence.sub hs) (holder_of_C1 hg)
  obtain ⟨D,hD,_,_,hβ,bd⟩ := hb.divergence
  obtain ⟨T,hT,_,_,hγ,bt⟩ := hs
  have ev : ∀ᶠ x in 𝓝 (0:SpatialPoint), x ∈ V ∧ x ∈ W ∧ x ∈ D ∧ x ∈ T ∧
      ContDiffAt ℝ 1 b x ∧ ContDiffAt ℝ 1 A x ∧ ContDiffAt ℝ 2 f x := by
    filter_upwards [hv,hW,hD,hT,hb.regular.eventually (by simp),
      ha.regular.eventually (by simp),hf.eventually (by simp)] with x a b c d e j k
    exact ⟨a,b,c,d,e,j,k⟩
  obtain ⟨R,hR,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ev
  let K := closedBall (0:SpatialPoint) R
  let U := ball (0:SpatialPoint) R
  have hit : U ⊆ K := ball_subset_closedBall
  have cf : ∀ x ∈ K, ContDiffAt ℝ 2 f x := fun _ hx => (sub hx).2.2.2.2.2.2
  have ca : ∀ x ∈ K, ContDiffAt ℝ 1 A x := fun _ hx => (sub hx).2.2.2.2.2.1
  have cb : ∀ x ∈ K, ContDiffAt ℝ 1 b x := fun _ hx => (sub hx).2.2.2.2.1
  have pd : ∀ x ∈ K, PositiveFieldAt A x := fun _ hx => hp _ (sub hx).1
  have cs : ContinuousOn s K := (bt.continuousOn hγ).mono (fun _ hx => (sub hx).2.2.2.1)
  have cd : ContinuousOn (fieldDiv b) K := (bd.continuousOn hβ).mono (fun _ hx => (sub hx).2.2.1)
  have cn : ContDiffOn ℝ 1 A K := fun x hx => (ca x hx).contDiffWithinAt
  have cg : ContinuousOn (_root_.gradient f) K :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (fun y hy => ((cf y hy).continuousAt_fderiv (by norm_num)).continuousWithinAt)
  have eq := remove_drift cb cd cs cn.continuousOn cg (test R hR (fun _ hx => (sub hx).1))
  have small : U ⊆ W := fun _ hx => (sub (hit hx)).2.1
  have cq : ContDiffOn ℝ 1 (linFlux A) (U ×ˢ (univ : Set SpatialPoint)) :=
    fun x hx => (((ca x.1 (hit hx.1)).comp x contDiffAt_fst).clm_apply contDiffAt_snd).contDiffWithinAt
  obtain ⟨m,hm,ell⟩ := compact_state_ellipticity A K (isCompact_closedBall _ _)
    ⟨0,mem_closedBall_self hR.le⟩ cn.continuousOn (fun x hx => (pd x hx).2)
  refine classical_joint_holder hR (fun x hx => cf _ (hit hx)) hα (linFlux A) S cq
    ((cd.sub cs).mono hit) (pr.mono small) (fun j => (fo j).mono small) ?_ ?_
    (weak_test_components (cn.continuousOn.clm_apply cg) eq) i
  · intro x hx
    rw [linear_joint_principal A f (ca x (hit hx))]
    exact (pd x (hit hx)).1
  rw [linear_joint_principal A f ha.regular]
  exact ⟨m,hm,ell _ (mem_closedBall_self hR.le)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
