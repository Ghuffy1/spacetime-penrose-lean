import JSPPenrose.KruskalCurve
import JSPPenrose.SchwarzschildPolar

/-! The coordinate metric of the original slice is the Kruskal pullback through the horizon. -/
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

lemma tangent_metric (hm : 0 < m) (hz : D.Admissible z)
    (hg : DifferentiableAt ℝ g z) (he : g =ᶠ[𝓝 z] (coords F) ∘ D.j) (v : SpatialPoint) :
    D.G z v v = square m (P.s (D.j z)) (fderiv ℝ g z v) := by
  have hL := contMDiffAt_iff_contDiffAt.mp ((P.regular _).comp z hz.1)
  have hT := contMDiffAt_iff_contDiffAt.mp ((F.time_smooth _).comp z hz.1)
  have hA := contMDiffAt_iff_contDiffAt.mp ((C.angle_smooth hm _).comp z hz.1)
  have hid : g =ᶠ[𝓝 z] fun y => event m (P.L (D.j y)) (F.H₀ (D.j y)) (C.angle (D.j y)) := by
    filter_upwards [he] with y hy
    exact hy.trans (event_eq hm (P.positive _) (P.bounds _).2 _ _)
  have h0 := square_curve (L := P.L ∘ D.j) hm (P.positive (D.j z)) (P.bounds (D.j z)).2
    (hL.differentiableAt (by simp)) (hT.differentiableAt (by simp))
    (hA.differentiableAt (by simp)) hg hid v
  rw [D.one_deriv hz (P.regular _),D.one_deriv hz (F.time_smooth _),
    D.one_deriv hz (C.angle_smooth hm _)] at h0
  exact (hz.2.2.2.2 v v).trans ((F.initial_polar hm _ _).trans h0.symm)

lemma interior_pullback (hm : 0 < m) (hg : D.Extends (coords F) g) (v : SpatialPoint) :
    ∀ᶠ y in 𝓝 D.p, 0 < D.A.t y →
      D.G y v v = square m (D.N y) (fderiv ℝ g y v) := by
  filter_upwards [D.on_side,hg.1,eventually_eventually_nhds.mpr hg.2] with y h hs hj
  intro ht
  obtain ⟨hz,hN,_⟩ := h ht
  rw [hN]
  apply tangent_metric (F := F) hm hz (hs.differentiableAt (by simp))
  exact (hj.and (D.A.t.continuous.continuousAt.eventually (lt_mem_nhds ht))).mono
    fun _ he => he.1 he.2

lemma on_face_eq {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f h : SpatialPoint → Y}
    (hf : ContinuousAt f D.p) (hh : ContinuousAt h D.p)
    (he : ∀ᶠ z in 𝓝 D.p, 0 < D.A.t z → f z = h z) : f D.p = h D.p :=
  tendsto_nhds_unique_of_frequently_eq hf.tendsto hh.tendsto
    (((D.A.approach D.face).and_eventually he).mono fun _ ht => ht.2 ht.1)

theorem seam_pullback (hm : 0 < m) (h0 : D.N D.p = 0) (hg : D.Extends (coords F) g)
    (v : SpatialPoint) :
    D.G D.p v v = square m 0 (fderiv ℝ g D.p v) := by
  have hG : ContinuousAt (fun y => D.G y v v) D.p :=
    (D.g_reg.self_of_nhds.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  have hf : ContinuousAt (fun y => fderiv ℝ g y v) D.p :=
    (hg.1.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply continuousAt_const
  have ht := D.regular_N.self_of_nhds.continuousAt.tendsto.prodMk_nhds hf.tendsto
  have hq := (square_cont (m := m) (h0.trans_lt zero_lt_one) (fderiv ℝ g D.p v)).tendsto.comp ht
  have hc : ContinuousAt (fun y => square m (D.N y) (fderiv ℝ g y v)) D.p := hq
  have he := on_face_eq (D := D) hG hc (interior_pullback hm hg v)
  exact he.trans (congrArg (fun s => square m s (fderiv ℝ g D.p v)) h0)

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
