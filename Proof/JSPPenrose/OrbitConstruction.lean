import JSPPenrose.OrbitCut
import JSPPenrose.OrbitSlice

/-! The physical stationary system produces an actual static slice, allowing interior null points. -/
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


variable [ConnectedSpace X] [NoncompactSpace X] [Nonempty T]
  {e : AsymptoticEnd X} {t : ℝ} {v : SpatialPoint}
  (A : StationaryEnd e R t v)
include H L cover hm hu h A


theorem construct_static :
    ∃ (P : Static (positiveSet R)) (S : Slice P),
      Nonempty (Restriction S R Subtype.val) ∧ S.twistFree ∧
      Set.range (Subtype.val : positiveSet R → X) =
        (𝓡∂ 3).interior X ∩ {x | 0 < R.N x} ∧
      ∀ᶠ x in cocompact X, x ∈ Set.range (Subtype.val : positiveSet R → X) := by
  obtain ⟨g,⟨B⟩⟩ := construct_region H L cover hm hu h A
  have D := conditions H L cover hm hu h e
  refine ⟨B.model,B.slice,⟨B.restriction⟩,B.restriction.no_twist H ?_,?_,?_⟩
  · exact fun y => A.zero D y.property
  · rw [B.image,inter_eq_right.mpr]
    intro y hy
    by_contra hn
    exact (show 0 < R.N y from hy).ne' (D.boundary y hn)
  · rw [B.image]
    exact A.norm_limit.eventually_const_lt zero_lt_one

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
