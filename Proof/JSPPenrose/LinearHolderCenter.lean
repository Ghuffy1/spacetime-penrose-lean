import JSPPenrose.LinearInteriorHessian
import JSPPenrose.LinearJointFlux
import JSPPenrose.TestComponents

/-! Recovering classical second derivatives at a point from the interior weak equation with Hölder data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


def PositiveFieldAt (A : LinearField) (x : SpatialPoint) : Prop :=
  (A x : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric ∧
  ∀ v : SpatialPoint, v ≠ 0 → 0 < inner ℝ (A x v) v

def LinearTests (A : LinearField) (f s : SpatialPoint → ℝ) (r : ℝ) : Prop :=
  ∀ φ, IsTestFn (ball (0:SpatialPoint) r) φ →
    (∫ x in ball (0:SpatialPoint) r, inner ℝ (A x (_root_.gradient f x)) (_root_.gradient φ x)) =
      ∫ x in ball (0:SpatialPoint) r, s x * φ x

theorem linear_holder_center {A : LinearField} {f s : SpatialPoint → ℝ}
    (ha : FirstHolder A) (hf : ContDiffAt ℝ 1 f 0)
    (hg : HolderAtZero (_root_.gradient f)) (hs : HolderAtZero s)
    (hp : ∀ᶠ x in 𝓝 0, PositiveFieldAt A x)
    (eq : ∃ V ∈ 𝓝 (0:SpatialPoint), ∀ r > (0:ℝ), closedBall (0:SpatialPoint) r ⊆ V →
      LinearTests A f s r) : ContDiffAt ℝ 2 f 0 := by
  obtain ⟨V,hV,test⟩ := eq
  obtain ⟨W,hW,C,α,hα,pr,fo⟩ := linear_joint_holder ha hs hg
  obtain ⟨D,hD,_,_,hβ,bs⟩ := hs
  have ev : ∀ᶠ x in 𝓝 (0:SpatialPoint), x ∈ V ∧ x ∈ W ∧ x ∈ D ∧
      PositiveFieldAt A x ∧ ContDiffAt ℝ 1 A x ∧ ContDiffAt ℝ 1 f x := by
    filter_upwards [hV,hW,hD,hp,ha.regular.eventually (by simp),hf.eventually (by simp)]
      with x a b c d e j
    exact ⟨a,b,c,d,e,j⟩
  obtain ⟨R,hR,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ev
  let K := closedBall (0:SpatialPoint) R
  have cf : ∀ x ∈ K, ContDiffAt ℝ 1 f x := fun _ hx => (sub hx).2.2.2.2.2
  have ca : ∀ x ∈ K, ContDiffAt ℝ 1 A x := fun _ hx => (sub hx).2.2.2.2.1
  have pd : ∀ x ∈ K, PositiveFieldAt A x := fun _ hx => (sub hx).2.2.2.1
  have cs : ContinuousOn s K := (bs.continuousOn hβ).mono (fun _ hx => (sub hx).2.2.1)
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have lt : r < R := half_lt_self hR
  have cn : ContDiffOn ℝ 1 A K := fun x hx => (ca x hx).contDiffWithinAt
  obtain ⟨H,first,second⟩ := linear_interior_hessian hr lt cf cn cs
    (fun x hx => (pd x hx).2) (test R hR (fun _ hx => (sub hx).1))
  obtain ⟨m,hm,ell⟩ := compact_state_ellipticity A K (isCompact_closedBall _ _)
    ⟨0,mem_closedBall_self hR.le⟩ cn.continuousOn (fun x hx => (pd x hx).2)
  have hit : ball (0:SpatialPoint) r ⊆ K := ball_subset_closedBall.trans (closedBall_subset_closedBall lt.le)
  have small : ball (0:SpatialPoint) r ⊆ W := fun _ hx => (sub (hit hx)).2.1
  have q : ContinuousOn (fun x => A x (_root_.gradient f x)) K :=
    cn.continuousOn.clm_apply ((InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (fun y hy => ((cf y hy).continuousAt_fderiv one_ne_zero).continuousWithinAt))
  have cq : ContDiffOn ℝ 1 (linFlux A) (ball (0:SpatialPoint) r ×ˢ (univ : Set SpatialPoint)) :=
    fun x hx => (((ca x.1 (hit hx.1)).comp x contDiffAt_fst).clm_apply contDiffAt_snd).contDiffWithinAt
  have ht := weak_test_components (q.mono (closedBall_subset_closedBall lt.le))
    (test r hr (fun _ hx => (sub (closedBall_subset_closedBall lt.le hx)).1))
  obtain ⟨t,ht',_,reg⟩ := exists_C2_ball_of_C1_joint_flux 0 r hr f
    (fun x hx => (cf x (hit hx)).contDiffWithinAt) H first second C α hα
    (linFlux A) s cq (cs.mono hit) (pr.mono small) (fun i => (fo i).mono small)
    (fun x hx => by
      rw [linear_joint_principal A f (ca x (hit hx))]
      exact (pd x (hit hx)).1)
    (fun x hx => by
      rw [linear_joint_principal A f (ca x (hit hx))]
      exact ⟨m,hm,ell _ (hit hx)⟩) ht
  exact reg.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self ht'))

end JSPPenrose.FixedProfileJet.ExhaustionData
