import JSPPenrose.BrayHalfWallJoin
import JSPPenrose.BrayHalfWallStrip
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

local instance BrayHalfWallUnionMeas : MeasurableSpace M := borel M
local instance BrayHalfWallUnionBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}

namespace Wall
variable {A B C : Wall data}


theorem Apart.side (h : A.Apart B) : h.join.side = A.side ∩ B.side := by
  ext p
  change |A.v p + B.v p| < 1 ↔ |A.v p| < 1 ∧ |B.v p| < 1
  rcases h p with ha|hb
  · simp [ha]
  simp [hb]

theorem Apart.room (h : A.Apart B) : h.join.room = A.room ∪ B.room := by
  ext p
  change wallBand (A.v p + B.v p) ↔ wallBand (A.v p) ∨ wallBand (B.v p)
  rcases h p with ha|hb
  · norm_num [ha,wallBand]
  norm_num [hb,wallBand]

theorem Apart.pair_join (h : A.Apart B) (ha : A.Pair C) (hb : B.Pair C) :
    h.join.Pair C := by
  constructor
  · intro p hp
    rw [h.room] at hp
    change C.v (chooseTurn A B p) = C.v p
    rcases hp with h₁|h₂
    · rw [(h.first h₁).2,ha.left _ h₁]
    rw [(h.second h₂).2,hb.left _ h₂]
  · intro p hp
    change A.v (C.R p) + B.v (C.R p) = A.v p + B.v p
    rw [ha.right _ hp,hb.right _ hp]
  intro p hp hq
  rw [h.room] at hp
  change chooseTurn A B (C.R p) = C.R (chooseTurn A B p)
  rcases hp with h₁|h₂
  · have hh : C.R p ∈ A.room := by
      change wallBand (A.v (C.R p))
      rw [ha.right _ hq]
      exact h₁
    rw [(h.first hh).2,(h.first h₁).2,ha.commute p h₁ hq]
  have hh : C.R p ∈ B.room := by
    change wallBand (B.v (C.R p))
    rw [hb.right _ hq]
    exact h₂
  rw [(h.second hh).2,(h.second h₂).2,hb.commute p h₂ hq]

variable {D : Wall data}

def Strip.join (s : Strip A B C) (h : A.Apart D) (hd : ∀ p, D.v (s.path p) = 0) :
    Strip h.join B C where
  path := s.path
  continuous := s.continuous
  first := fun p => by
    rw [h.side]
    refine ⟨s.first p,?_⟩
    change |D.v _| < 1
    simp [hd]
  second := s.second
  third := s.third
  bottom := s.bottom
  top := s.top
  center := s.center
  reflect := s.reflect

end Wall

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
