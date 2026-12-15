import JSPPenrose.KruskalGraphShift
import JSPPenrose.HorizonClosedGraph

/-! Metric, shift and time-translation identities on an interior germ in the original coordinates. -/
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

open ContinuousLinearMap

structure Matches (D : Patch S) (m : ℝ) (g : SpatialPoint → Space) (y : SpatialPoint) : Prop where
  regular : ContDiffAt ℝ ∞ g y
  lapse : 0 < D.u y
  below : D.N y < 1
  norm : Kruskal.product (g y) = Kruskal.capacity (D.N y)
  sign : (g y).1.1 < 0 ∧ 0 < (g y).1.2
  sphere : ‖(g y).2‖ = 1
  first : ∀ v w, D.G y v w = bil m (D.N y) (fderiv ℝ g y v) (fderiv ℝ g y w)
  dual : ∀ v, bil m (D.N y) (generator m (g y)) (fderiv ℝ g y v) = D.G y (D.X y) v

theorem matching (hm : 0 < m) (hg : D.Extends (coords F) g) :
    ∀ᶠ y in 𝓝 D.p, 0 < D.A.t y → D.Matches m g y := by
  filter_upwards [D.on_side,hg.1,eventually_eventually_nhds.mpr hg.2] with y hy hs hj
  intro ht
  obtain ⟨hz,hN,_⟩ := hy ht
  have he : g =ᶠ[𝓝 y] (coords F) ∘ D.j :=
    (hj.and (D.A.t.continuous.continuousAt.eventually (lt_mem_nhds ht))).mono
      fun _ hv => hv.1 hv.2
  have hd := hs.differentiableAt (by simp)
  have hv : 0 < Kruskal.weight (P.L (D.j y)) :=
    mul_pos (Kruskal.factor_pos (P.bounds _).2) (P.positive _)
  have he' : g y = event m (P.L (D.j y)) (F.H₀ (D.j y)) (C.angle (D.j y)) :=
    he.self_of_nhds.trans (coords_event F hm _)
  refine ⟨hs,hz.2.2.1.symm ▸ S.positive _,hN.trans_lt (P.bounds _).2,?_,?_,?_,?_,?_⟩
  · rw [hN,he']
    exact Kruskal.radius_eq _ _ _ _
  · rw [he']
    exact ⟨neg_neg_of_pos (mul_pos hv (Real.exp_pos _)),mul_pos hv (Real.exp_pos _)⟩
  · rw [he']
    exact C.unit hm _
  · intro v w
    rw [hN]
    have h := tangent_metric hm hz hd he (v+w)
    have hsym : D.G y w v = D.G y v w := by rw [hz.2.2.2.2,hz.2.2.2.2,S.g.metric.symm]
    simp only [map_add,add_apply,hsym,polarize] at h
    rw [tangent_metric hm hz hd he v,tangent_metric hm hz hd he w] at h
    linarith only [h]
  · intro v
    rw [hN]
    exact tangent_shift hm hz hd he v

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
