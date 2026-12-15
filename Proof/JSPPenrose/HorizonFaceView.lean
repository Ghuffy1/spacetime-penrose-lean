import JSPPenrose.HorizonFacePlacement

/-! A continuous surface parameter near the boundary obtained by projection in the ambient chart. -/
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


open EmbeddedSurface Face.Jets
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
  {Y : EmbeddedSurface X T} {p : T} {n : ∀ p : T, SpatialTangent (Y.map p)}
  (cover : Set.range Y.map = (𝓡∂ 3).boundary X)

include cover

theorem surface_view (hp : Y.map p = o) :
    ∃ v : E → T, v (C o) = p ∧ ContinuousAt v (C o) ∧
      ∀ᶠ z in 𝓝 (C o), A.t z = 0 → z ∈ (C).target ∧ Y.map (v z) = (C).symm z := by
  let : Nonempty T := ⟨p⟩
  have hb : o ∈ (𝓡∂ 3).boundary X := hp ▸ Twist.boundary_mem cover p
  let q : E → E := Face.Jets.proj A
  have hq : q (C o) = C o := proj_fix A (center hb)
  have ht : Tendsto q (𝓝 (C o)) (𝓝[U] (C o)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun z => ?_⟩
    · have hg : Tendsto q (𝓝 (C o)) (𝓝 (q (C o))) := (Face.Jets.proj A).continuous.tendsto _
      rwa [hq] at hg
    rw [← half]
    exact proj_mem A _
  let v := Function.invFun Y.map ∘ (C).symm ∘ q
  have he : ∀ᶠ z in 𝓝 (C o), q z ∈ (C).target ∧ Y.map (v z) = (C).symm (q z) := by
    filter_upwards [ht.eventually (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) o)] with z hz
    refine ⟨hz,Function.invFun_eq ?_⟩
    change (C).symm (q z) ∈ Set.range Y.map
    rw [cover,edge ((C).map_target hz),(C).right_inv hz]
    exact proj_zero A z
  have hy : Y.map (v (C o)) = o := by
    rw [he.self_of_nhds.2,hq,(C).left_inv (mem_extChartAt_source o)]
  refine ⟨v,Y.smoothEmbedding.isEmbedding.injective (hy.trans hp.symm),?_,?_⟩
  · unfold ContinuousAt
    rw [Y.smoothEmbedding.isEmbedding.isInducing.nhds_eq_comap,tendsto_comap_iff,hy]
    exact ((out o).comp ht).congr' (he.mono fun _ h => h.2.symm)
  filter_upwards [he] with z hz
  intro h
  change Face.Jets.proj A z ∈ (C).target ∧ Y.map (v z) = (C).symm (Face.Jets.proj A z) at hz
  rwa [proj_fix A h] at hz

end Robinson.Patch.Chart
end JSPPenrose.FixedProfileJet.ExhaustionData
