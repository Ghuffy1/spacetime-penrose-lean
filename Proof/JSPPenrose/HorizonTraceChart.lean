import JSPPenrose.HorizonBranches

/-! The boundary tensor in the lapse law is the original second fundamental form expressed in the local axes. -/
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

variable {c : X → SpatialPoint} {A : X → Space}


def localTensor (d : SmoothInitialData X) (c : X → SpatialPoint)
    (ψ : SpatialPoint → X) (y v w : SpatialPoint) :=
  d.secondFundamentalForm (ψ y) (axes c v (ψ y)) (axes c w (ψ y))

def FaceMap (D : Patch S) (c : X → SpatialPoint) (i : M → X) (ψ : SpatialPoint → X) :=
  ∀ᶠ z in 𝓝 D.p, D.A.t z = 0 → Coordinate c (ψ z) ∧
    Tendsto (i ∘ D.j) (𝓝[D.side] z) (𝓝 (ψ z))

variable {ψ : SpatialPoint → X}

theorem Placed.traces (H : D.Placed i x c) (O : Original S d i) (hψ : D.FaceMap c i ψ) :
    D.Traces (localTensor d c ψ) := by
  have ha := eventually_nhdsWithin_iff.mp (H.axes_near O)
  filter_upwards [hψ,eventually_eventually_nhds.mpr ha] with z hz hj ht
  obtain ⟨hc,he⟩ := hz ht
  intro v w
  apply (((hc.tensor_cont d v w).2.tendsto).comp he).congr'
  filter_upwards [eventually_nhdsWithin_iff.mpr hj] with y hy
  change d.secondFundamentalForm (i (D.j y)) _ _ = _
  rw [tensor,O.second,hy,hy]
  rfl

theorem Placed.metric_at_face (H : D.Placed i x c) (O : Original S d i)
    (hψ : D.FaceMap c i ψ) : ∀ᶠ z in 𝓝 D.p, D.A.t z = 0 → ∀ v w,
      D.G z v w = d.metric.inner (ψ z) (axes c v (ψ z)) (axes c w (ψ z)) := by
  have ha := eventually_nhdsWithin_iff.mp (H.axes_near O)
  filter_upwards [hψ,eventually_eventually_nhds.mpr ha,D.g_reg,
    eventually_eventually_nhds.mpr D.on_side] with z hz hj hg hs ht
  obtain ⟨hc,he⟩ := hz ht
  intro v w
  have : (𝓝[D.side] z).NeBot := frequently_iff_neBot.mp (D.A.approach ht)
  have h : ContinuousAt (fun y => D.G y v w) z :=
    (hg.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  apply tendsto_nhds_unique_of_eventuallyEq h.continuousWithinAt.tendsto
    (((hc.tensor_cont d v w).1.tendsto).comp he)
  filter_upwards [eventually_nhdsWithin_iff.mpr hj,eventually_nhdsWithin_iff.mpr hs]
    with y hy hh
  rw [hh.1.2.2.2.2,O.first,hy,hy]
  rfl

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
