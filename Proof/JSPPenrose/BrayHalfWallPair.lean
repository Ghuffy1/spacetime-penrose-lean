import JSPPenrose.BrayHalfWallFace
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfWallPairMeas : MeasurableSpace M := borel M
local instance BrayHalfWallPairBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}

namespace Wall
variable {A B C : Wall data}


def Holds (A B : Wall data) := ∀ p ∈ A.room, B.v (A.R p) = B.v p

structure Pair (A B : Wall data) : Prop where
  left : A.Holds B
  right : B.Holds A
  commute : ∀ p ∈ A.room, p ∈ B.room → A.R (B.R p) = B.R (A.R p)

theorem Pair.symm (h : A.Pair B) : B.Pair A :=
  ⟨h.right,h.left,fun p hp hq => (h.commute p hq hp).symm⟩

variable (hi : ∀ p : M, (I₃).IsInteriorPoint p) (hs : A.side.Nonempty) (ht : B.side.Nonempty)

theorem Holds.side (h : A.Holds B) : (A.fold hi hs).Invariant B.side := by
  intro p hp
  change |B.v (A.R p)| < 1 ↔ |B.v p| < 1
  rw [h p hp]

theorem Holds.room (h : A.Holds B) : (A.fold hi hs).Invariant B.room := by
  intro p hp
  change wallBand (B.v (A.R p)) ↔ wallBand (B.v p)
  rw [h p hp]

theorem Holds.face (h : A.Holds B) (a : ℝ) : (A.fold hi hs).Invariant (B.face a) := by
  intro p hp
  change B.v (A.R p) = a ↔ B.v p = a
  rw [h p hp]

theorem Holds.even (h : A.Holds B) (a : ℝ) : (A.fold hi hs).EvenValue (fun x => B.v x - a) := by
  intro p hp
  change B.v (A.R p) - a = _
  rw [h p hp]

theorem Holds.respects (h : A.Holds B) : (Potential.direct B.smooth).Respects (A.fold hi hs) false := by
  intro p hp
  refine ⟨0,?_⟩
  filter_upwards [A.open_room.eventually_mem hp] with y hy
  change B.v (A.R y) = 0 + 1 * B.v y
  rw [h _ hy,one_mul,zero_add]

theorem Pair.compatible (h : A.Pair B) : (A.fold hi hs).Compatible (B.fold hi ht) :=
  ⟨h.left.side hi hs,h.left.room hi hs,h.right.side hi ht,h.right.room hi ht,h.commute⟩

theorem fold_mem (hp : |A.v p| < 3/2) : p ∈ (A.fold hi hs).collar := by
  by_cases hx : |A.v p| < 1
  · exact Or.inl hx
  exact Or.inr ⟨by linarith,hp⟩

end Wall

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
