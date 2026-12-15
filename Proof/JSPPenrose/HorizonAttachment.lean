import JSPPenrose.HorizonRay

/-! Attaching a one-sided interior chart to its limit in the original space. -/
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

variable {X : Type*} [TopologicalSpace X] {i : M → X} {x : X}

def side (D : Patch S) := {y | 0 < D.A.t y}

structure Attached (D : Patch S) (m : ℝ) (i : M → X) (x : X) : Prop where
  branch : (∃ f, D.RegularBranch m f) ∨ D.Bifurcate
  fills : map D.j (𝓝[D.side] D.p) = comap i (𝓝 x)

theorem side_neBot (D : Patch S) : (𝓝[D.side] D.p).NeBot :=
  frequently_iff_neBot.mp (D.A.approach D.face)

namespace Attached
variable (H : D.Attached m i x)

include H
lemma tendsto : Tendsto (i ∘ D.j) (𝓝[D.side] D.p) (𝓝 x) := by
  rw [← tendsto_map'_iff, H.fills]
  exact tendsto_comap

lemma in_closure : x ∈ closure (Set.range i) := by
  have := D.side_neBot
  exact mem_closure_of_tendsto H.tendsto (Eventually.of_forall fun _ => Set.mem_range_self _)

theorem trace {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M → E} {a : SpatialPoint → E} (he : D.Extends f a) :
    Tendsto f (comap i (𝓝 x)) (𝓝 (a D.p)) := by
  rw [← H.fills,tendsto_map'_iff]
  exact (he.1.self_of_nhds.continuousAt.continuousWithinAt.tendsto).congr'
    (eventually_nhdsWithin_iff.mpr he.2)

theorem value {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M → E} {a : SpatialPoint → E} {A : X → E} (he : D.Extends f a)
    (hc : Continuous A) (ha : ∀ p, A (i p) = f p) : A x = a D.p := by
  have : (comap i (𝓝 x)).NeBot := by
    rw [← H.fills]
    exact D.side_neBot.map _
  have ht : Tendsto f (comap i (𝓝 x)) (𝓝 (A x)) :=
    ((hc.tendsto x).comp (tendsto_comap (f := i))).congr' (Eventually.of_forall ha)
  exact tendsto_nhds_unique ht (H.trace he)

end Attached

def ray (C : P.Isotropic m) (a : SpatialPoint) (l : ℝ) :=
  C.chart.chart.symm (Static.rad m l • a)

theorem ray_hits (h : P.Calibrated m) (H : D.Attached m i x)
    {a : SpatialPoint → SpatialPoint} (ha : D.Extends C.angle a)
    (R : Parameter D F) (hu : ∀ᶠ y in 𝓝 D.p, ‖a y‖ = 1) :
    Tendsto (i ∘ ray C (a D.p)) (𝓝[>] (0:ℝ)) (𝓝 x) := by
  intro V hV
  have he := eventually_nhdsWithin_iff.mp (H.tendsto.eventually (show ∀ᶠ y in 𝓝 x, y ∈ V from hV))
  apply mem_of_superset (R.sphere_tail h.mass (norm_zero_at_patch H.branch) ha hu he)
  rintro l ⟨y,hy,ht,hl,hA⟩
  have hj : ray C (a D.p) l = D.j y := by
    have hm := congrFun (C.multiply h.mass) (D.j y)
    change Static.rad m (P.L (D.j y)) • C.angle (D.j y) = _ at hm
    rw [hl,hA] at hm
    rw [ray,hm,C.chart.chart.left_inv (C.mem _)]
  change i (ray C (a D.p) l) ∈ V
  rw [hj]
  exact hy ht

end Patch
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
