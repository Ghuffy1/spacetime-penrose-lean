import JSPPenrose.OrbitOpen
import JSPPenrose.OrbitRegion

/-! The positive-norm open set with its own manifold structure yields a timelike stationary region. -/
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


open TopologicalSpace
def positiveSet (R : Potentials d) : Opens X :=
  ⟨{x | 0 < R.N x},isOpen_lt continuous_const R.regular.continuous⟩

variable [ConnectedSpace X] [NoncompactSpace X] [Nonempty T]
  {e : AsymptoticEnd X} {t : ℝ} {v : SpatialPoint}
  (A : StationaryEnd e R t v)
include H L cover hm hu h A

theorem construct_region : ∃ g : SmoothInitialData (positiveSet R),
    Nonempty (Orbit.Region g R Subtype.val) := by
  have hn (y : positiveSet R) : 0 < R.N y.val := y.property
  let D := conditions H L cover hm hu h e
  have hi (y : positiveSet R) : (𝓡∂ 3).IsInteriorPoint y.val := by
    by_contra hy
    exact (hn y).ne' (D.boundary _ hy)
  obtain ⟨w,hw⟩ := (A.norm_limit.eventually_const_lt zero_lt_one).exists
  let : Nonempty (positiveSet R) := ⟨⟨w,hw⟩⟩
  let g := Orbit.data d hi
  have G : Preserves g d Subtype.val := Orbit.preserves hi d
  have hp : ∀ y : positiveSet R, 0 < R.u y.val := fun y => hu _ (hi y)
  have hv (y : positiveSet R) : Vanishes R y.val := intrinsic_vanish H L cover hm hu h A (hn y)
  let r := Function.invFun (Subtype.val : positiveSet R → X)
  have hr : Function.LeftInverse r (Subtype.val : positiveSet R → X) :=
    Function.leftInverse_invFun Subtype.val_injective
  obtain ⟨p⟩ := (inferInstance : Nonempty T)
  have hs : ∃ x, R.N x < 1 := ⟨Y.map p,(boundary_norm L p).trans_lt zero_lt_one⟩
  refine ⟨g,⟨⟨G,(positiveSet R).isOpen.isOpenEmbedding_subtypeVal,r,hr,
    Orbit.retract_reg hr,Orbit.inside hi,?_,A.norm_limit,hs,G.timelike H hp hn hv⟩⟩⟩
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact hn y
  exact fun hx => ⟨⟨x,hx⟩,rfl⟩

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
