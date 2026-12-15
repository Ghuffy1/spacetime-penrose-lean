import JSPPenrose.HorizonOrientation
import JSPPenrose.HorizonFaceAtlas
import JSPPenrose.OrbitConstruction

/-! Construct the full boundary atlas of the actual positive region and separate the end estimate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

open EmbeddedSurface
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
  {Y : EmbeddedSurface X T} {p : T}
  {n : ∀ p, SpatialTangent (Y.map p)} {σ : T → Bool} {m : ℝ}
  {f : X → ℝ}

open SchwarzschildGraph
variable (H : Equations R) (L : Patch.SignedSurface Y R n σ m)

variable [T2Space X] [T2Space T] [CompactSpace T]
    {a b : T → ℝ} {Z : SurfaceVectorField T}
    (cover : Set.range Y.map = (𝓡∂ 3).boundary X)
    (hm : 0 < m) (hu : ∀ x ∈ (𝓡∂ 3).interior X, 0 < R.u x)
    (h : FaceTest.Tests Y d (R.u ∘ Y.map) a Z b)

local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩



variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {P : Static M} {S : Slice P} {i : M → X}

include H L cover hm hu h
open Patch.Chart in
theorem atlas (O : Restriction S R i)
    (hi : Set.range i = (𝓡∂ 3).interior X ∩ {x | 0 < R.N x}) :
    Patch.FaceAtlas Y n S i := by
  intro x hx
  obtain ⟨p,rfl⟩ := face_of_exterior cover hx
  obtain ⟨B⟩ := extend_fields R (Y.map p)
  have hb := boundary_mem cover p
  obtain ⟨hs,hn⟩ := inward_side H L cover hm hu h p
  have hf : Fills i (Y.map p) := by
    filter_upwards [hs] with y hy
    intro h'
    specialize hy h'
    rw [hi]
    refine ⟨?_,hy⟩
    by_contra h0
    obtain ⟨q,rfl⟩ := face_of_exterior cover h0
    exact hy.ne' (boundary_norm L q)
  have hj : ∀ y ∈ Set.range i, y ∈ (𝓡∂ 3).interior X := by
    rw [hi]
    exact fun _ h => h.1
  obtain ⟨v,hv⟩ := placed_view O B hb hf cover rfl hj hn
  exact ⟨_,_,v,hv⟩

variable [ConnectedSpace X] [NoncompactSpace X] [Nonempty T]
  {e : AsymptoticEnd X} {t : ℝ} {v : SpatialPoint}
  (A : StationaryEnd e R t v)
include A


theorem end_to_schwarzschild
    (E : ∀ (P : Static (positiveSet R)) (S : Slice P),
      Restriction S R Subtype.val →
        Nonempty (Static.EndData P m (comap Subtype.val (cocompact X)))) :
    ∃ F, Patch.Realizes d m F := by
  obtain ⟨P,S,⟨O⟩,ht,hi,he⟩ := construct_static H L cover hm hu h A
  obtain ⟨D⟩ := E P S O
  exact O.physical_rigidity hm hu (fun x => (H.active x).2.1) hi ht D he
    (atlas H L cover hm hu h O hi) L h

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
