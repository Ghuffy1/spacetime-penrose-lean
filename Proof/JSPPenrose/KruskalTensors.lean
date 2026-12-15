import JSPPenrose.KruskalPlacement

/-! Recovering both prescribed tensors at each boundary point of the original manifold. -/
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

namespace Placed
variable (H : D.Placed i x c)
include H

omit H in
lemma axes_at (O : Original S d i) (hz : D.Admissible z) (hc : Coordinate c (i (D.j z)))
    (he : (c ∘ i ∘ D.j) =ᶠ[𝓝 z] id) (v : SpatialPoint) :
    mfderiv (𝓡∂ 3) (𝓡∂ 3) i (D.j z) (D.J z v) = axes c v (i (D.j z)) := by
  have hi := (O.smooth (D.j z)).mdifferentiableAt (by simp)
  have hj := hz.1.mdifferentiableAt (by simp)
  have ha := mfderiv_comp_apply z (hc.reg.mdifferentiableAt (by simp)) (hi.comp z hj) v
  rw [mfderiv_eq_fderiv (f := c ∘ i ∘ D.j),he.fderiv_eq,fderiv_id] at ha
  apply hc.invertible.injective
  rw [hc.axes_right]
  rw [mfderiv_comp_apply z hi hj] at ha
  exact ha.symm

lemma axes_near (O : Original S d i) :
    ∀ᶠ y in 𝓝[D.side] D.p, ∀ v, mfderiv (𝓡∂ 3) (𝓡∂ 3) i (D.j y) (D.J y v) =
      axes c v (i (D.j y)) := by
  filter_upwards [H.limit.eventually H.valid,
    eventually_nhdsWithin_iff.mpr D.chart,
    (eventually_eventually_nhds.mpr H.inverse).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y hc hy hi ht
  apply axes_at O hy hc
  exact (hi.and (D.A.t.continuous.continuousAt.eventually
    (lt_mem_nhds (show 0 < D.A.t y from ht)))).mono fun _ h => h.1 h.2

theorem metric (O : Original S d i) (v w : SpatialPoint) :
    d.metric.inner x (axes c v x) (axes c w x) = D.G D.p v w := by
  have := D.side_neBot
  have h := ((H.valid.self_of_nhds.tensor_cont d v w).1.tendsto).comp H.limit
  have hc : ContinuousAt (fun y => D.G y v w) D.p :=
    (D.g_reg.self_of_nhds.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const
  apply tendsto_nhds_unique h (hc.continuousWithinAt.tendsto.congr' _)
  filter_upwards [H.axes_near O,eventually_nhdsWithin_iff.mpr D.chart] with y hy hz
  change D.G y v w = d.metric.inner (i (D.j y)) _ _
  change D.Admissible y at hz
  rw [hz.2.2.2.2,O.first,hy,hy]
  rfl

theorem prescribed (O : Original S d i) (v w : SpatialPoint) :
    Tendsto (fun y => D.tensor y v w) (𝓝[D.side] D.p)
      (𝓝 (d.secondFundamentalForm x (axes c v x) (axes c w x))) := by
  apply (((H.valid.self_of_nhds.tensor_cont d v w).2.tendsto).comp H.limit).congr'
  filter_upwards [H.axes_near O] with y hy
  change d.secondFundamentalForm (i (D.j y)) _ _ = _
  rw [tensor,O.second,hy,hy]
  rfl

end Placed
end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
