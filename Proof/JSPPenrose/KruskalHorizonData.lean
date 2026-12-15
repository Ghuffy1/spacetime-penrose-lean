import JSPPenrose.KruskalTensors

/-! At each original horizon point the smooth map induces precisely the two prescribed tensors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}

namespace Patch
variable (D : Patch S) {z : SpatialPoint}

open SchwarzschildGraph Static.Isotropic.Realization

variable {D} {future : Bool}

open Kruskal
variable {F : Static.Isotropic.Realization S C} {g : SpatialPoint → Kruskal.Space}

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X}

variable {A : X → Space} {c : X → SpatialPoint}

/-- A local parametrization into the Kruskal chart in the null-product and
unit-direction convention. The tensor values are evaluated on the original tangent space. -/
def AtSeam (d : SmoothInitialData X) (m : ℝ) (A : X → Space) (x : X) : Prop :=
  AtHorizon (A x) ∧ ∃ (c : X → SpatialPoint) (g : SpatialPoint → Space) (n : Space),
    Coordinate c x ∧ ContDiffAt ℝ ∞ g (c x) ∧ A =ᶠ[𝓝 x] g ∘ c ∧
    Function.Injective (fderiv ℝ g (c x)) ∧ UnitFuture m 0 g (c x) n ∧
    ∀ v w : SpatialTangent x,
      d.metric.inner x v w =
        bil m 0 (fderiv ℝ g (c x) (diff c x v)) (fderiv ℝ g (c x) (diff c x w)) ∧
      d.secondFundamentalForm x v w =
        extrinsic m g 0 (c x) n (diff c x v) (diff c x w)

lemma seam_metric (hm : 0 < m) (h0 : D.N D.p = 0) (hg : D.Extends (coords F) g)
    (v w : SpatialPoint) :
    D.G D.p v w = bil m 0 (fderiv ℝ g D.p v) (fderiv ℝ g D.p w) := by
  have hc : ContinuousAt (fun y => D.G y v w) D.p :=
    (D.g_reg.self_of_nhds.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  have ht (u) := (vel_reg hg.1.self_of_nhds u).continuousAt
  rw [← h0]
  exact on_face_eq (D := D) hc
    (bil_cont m (h0.trans_lt zero_lt_one) D.regular_N.self_of_nhds.continuousAt (ht v) (ht w))
    ((matching hm hg).mono fun _ hy hh => (hy hh).first v w)

theorem Placed.at_seam (H : D.Placed i x c) (O : Original S d i) (L : Atlas S m i)
    (h : P.Calibrated m) (E : Extension F i A)
    (hr : (∃ f, D.RegularBranch m f) ∨ D.Bifurcate) : AtSeam d m A x := by
  have h0 := norm_zero_at_patch hr
  obtain ⟨g,hg,_⟩ := kruskal_extension F h hr
  obtain ⟨n,hn,he⟩ := smooth_normal h hg hr
  have hc := H.valid.self_of_nhds
  refine ⟨E.edge h (D := D) ⟨hr,H.fills L.embedding.injective⟩,c,g,n D.p,hc,?_,
    H.agrees L E hg,?_,?_,?_⟩
  · rw [H.center]; exact hg.1.self_of_nhds
  · rw [H.center]; exact immersion h.mass h0 hg
  · rw [H.center]; exact unit_at_seam h.mass h0 hg hn he
  intro v w
  rw [H.center]
  have hj := H.metric O (diff c x v) (diff c x w)
  have := D.side_neBot
  have hk := tendsto_nhds_unique (H.prescribed O (diff c x v) (diff c x w))
    (tensor_limit h.mass h0 hg hn he _ _)
  rw [hc.axes_left,hc.axes_left] at hj hk
  exact ⟨hj.trans (seam_metric h.mass h0 hg _ _),hk⟩

theorem AtSeam.regular (h : AtSeam d m A x) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, Space) ∞ A x ∧
      Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space) A x) := by
  obtain ⟨_,c,g,n,hc,hg,he,hi,_⟩ := h
  refine ⟨(hg.contMDiffAt.comp x hc.reg).congr_of_eventuallyEq he,?_⟩
  rw [he.mfderiv_eq,mfderiv_comp x (hg.contMDiffAt.mdifferentiableAt (by simp))
    (hc.reg.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  exact hi.comp hc.invertible.injective

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
