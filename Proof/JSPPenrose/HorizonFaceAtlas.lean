import JSPPenrose.HorizonFaceView
import JSPPenrose.EndPhysicalRigidity

/-! Surface views and signed coordinates from the physical embedding. -/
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


open EmbeddedSurface Face.Jets
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
  {Y : EmbeddedSurface X T} {p : T} {n : ∀ p : T, SpatialTangent (Y.map p)}
  (cover : Set.range Y.map = (𝓡∂ 3).boundary X)

include O B ho h cover in
theorem placed_view (hp : Y.map p = o) (hi : ∀ y ∈ Set.range i, y ∈ (𝓡∂ 3).interior X)
    (hin : ∀ᶠ q in 𝓝 p, 0 < A.t (diff C (Y.map q) (n q))) :
    ∃ v, (build O B ho h).FaceView i o C Y n v := by
  obtain ⟨v,hv,hc,he⟩ := surface_view cover hp
  refine ⟨v,placed O B ho h hi,?_,hc,?_,?_⟩
  · change ∀ᶠ z in 𝓝 (C o), A.t z = 0 → Coordinate C (Y.map (v z)) ∧
      Tendsto (i ∘ inverse O o) (𝓝[{y | 0 < A.t y}] z) (𝓝 (Y.map (v z)))
    filter_upwards [he,approaches O h] with z hz ht
    intro h0
    specialize hz h0
    rw [hz.2]
    exact ⟨coord ((C).map_target hz.1),ht hz.1⟩
  · change ∀ᶠ q in 𝓝 (v (C o)), A.t (C (Y.map q)) = 0
    rw [hv]
    have ht := Y.smoothEmbedding.contMDiff.continuous.tendsto p
    rw [hp] at ht
    filter_upwards [ht.eventually (extChartAt_source_mem_nhds (I := 𝓡∂ 3) o)] with q hq
    exact (edge hq).mp (Twist.boundary_mem cover q)
  · rw [← hv] at hin
    exact (hc.tendsto.eventually hin).mono fun _ hz _ => hz

end Robinson.Patch.Chart

end JSPPenrose.FixedProfileJet.ExhaustionData
