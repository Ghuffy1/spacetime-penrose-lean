import JSPPenrose.HorizonFaceBuild

/-! One-sided limits and coverage of the physical boundary patch. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Patch.Chart

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "E" => SpatialPoint
local notation "U" => Set.range (𝓡∂ 3)
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {o : X} {z : E}
local notation "C" => extChartAt (𝓡∂ 3) o
open BoundaryPoint


open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 155000

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {P : Static M} {S : Slice P} {i : M → X}
  (O : Restriction S R i)


variable (B : Fields R o) (ho : o ∈ (𝓡∂ 3).boundary X) (h : Fills i o)


include O h

lemma approaches :
    ∀ᶠ z in 𝓝 (C o), z ∈ (C).target →
      Tendsto (i ∘ inverse O o) (𝓝[{y | 0 < A.t y}] z) (𝓝 ((C).symm z)) := by
  filter_upwards [eventually_eventually_nhds.mpr (inverse_on O h)] with z hz
  intro ht
  apply ((continuousAt_extChartAt_symm'' ht).tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [hz.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy ht'
  exact (hy ht').2.1.symm

include B ho

lemma placed (hi : ∀ y ∈ Set.range i, y ∈ (𝓡∂ 3).interior X) :
    (build O B ho h).Placed i o C := by
  refine ⟨rfl,valid o,?_,?_,?_⟩
  · have ht := (approaches O h).self_of_nhds (mem_extChartAt_target o)
    rw [(C).left_inv (mem_extChartAt_source o)] at ht
    exact ht
  · exact (inverse_on O h).mono fun _ hy hp => (hy hp).2.2.2
  · filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ 3) o] with y hy
    intro hr
    constructor
    · change 0 < A.t (C y)
      have hl : 0 ≤ A.t (C y) := (chartAt (EuclideanHalfSpace 3) o y).property
      exact hl.lt_of_ne (fun hz => Set.disjoint_left.mp (𝓡∂ 3).disjoint_interior_boundary
        (hi y hr) ((edge hy).mpr hz.symm))
    · change i (O.r ((C).symm (C y))) = y
      rw [(C).left_inv hy,inv_eq O hr]

end Robinson.Patch.Chart
end JSPPenrose.FixedProfileJet.ExhaustionData
