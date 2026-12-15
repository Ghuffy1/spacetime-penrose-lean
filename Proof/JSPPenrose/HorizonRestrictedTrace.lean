import JSPPenrose.KillingRestriction
import JSPPenrose.HorizonTested

/-! Trace the spatial tensor to the face without assuming that the positive region fills the interior. -/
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

variable {A : X → Space}

variable {R : Potentials d} {c : X → SpatialPoint}

namespace Placed
variable (H : D.Placed i x c)
include H

omit H in
lemma restricted_axes (O : Restriction S R i) (hz : D.Admissible z) (hc : Coordinate c (i (D.j z)))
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

lemma near_restricted (O : Restriction S R i) :
    ∀ᶠ y in 𝓝[D.side] D.p, ∀ v, mfderiv (𝓡∂ 3) (𝓡∂ 3) i (D.j y) (D.J y v) =
      axes c v (i (D.j y)) := by
  filter_upwards [H.limit.eventually H.valid,
    eventually_nhdsWithin_iff.mpr D.chart,
    (eventually_eventually_nhds.mpr H.inverse).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y hc hy hi ht
  apply restricted_axes O hy hc
  exact (hi.and (D.A.t.continuous.continuousAt.eventually
    (lt_mem_nhds (show 0 < D.A.t y from ht)))).mono fun _ h => h.1 h.2

end Placed
variable {ψ : SpatialPoint → X}

theorem Placed.restricted_traces (H : D.Placed i x c) (O : Restriction S R i) (hψ : D.FaceMap c i ψ) :
    D.Traces (localTensor d c ψ) := by
  have ha := eventually_nhdsWithin_iff.mp (H.near_restricted O)
  filter_upwards [hψ,eventually_eventually_nhds.mpr ha] with z hz hj ht
  obtain ⟨hc,he⟩ := hz ht
  intro v w
  apply (((hc.tensor_cont d v w).2.tendsto).comp he).congr'
  filter_upwards [eventually_nhdsWithin_iff.mpr hj] with y hy
  change d.secondFundamentalForm (i (D.j y)) _ _ = _
  rw [tensor,O.second,hy,hy]
  rfl

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
