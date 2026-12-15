import JSPPenrose.BrayHalfFoldCommuting
import JSPPenrose.BrayHalfFoldDescent
import JSPPenrose.BrayHalfFoldCompact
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

local instance BrayHalfFoldTripleMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldTripleBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldTripleDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldTripleDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)


theorem descend_all [T2Space M] [SigmaCompactSpace M]
    (hi : ∀ x : M, (I₃).IsInteriorPoint x) (hn : data.volume (frontier U) = 0)
    (h : NonpositiveOn A.doubled Set.univ) : NonpositiveOn data U := by
  simpa only [inter_univ] using A.descend hi hn isOpen_univ
    (by simpa only [preimage_univ] using h)

namespace Box

variable (P : Box data U V W)

theorem compact_top : CompactSpace P.top.Double :=
  P.top.compact_double (P.mid.compact_next (P.first.compact_pair P.compact))

variable [T2Space M] [SigmaCompactSpace M]

theorem descend (hi : ∀ x : M, (I₃).IsInteriorPoint x)
    (hu : data.volume (frontier U) = 0)
    (hv : data.volume (frontier V) = 0)
    (hw : data.volume (frontier W) = 0)
    (h : NonpositiveOn P.top.doubled Set.univ) :
    NonpositiveOn data (U ∩ (V ∩ W)) := by
  have ht := P.top.descend_all P.mid.all_inside
    (P.mid.fold_frontier_null P.first.all_inside (P.first.fold_frontier_null hi hw)) h
  have hm := P.mid.descend P.first.all_inside (P.first.fold_frontier_null hi hv)
    (P.third.open_side.preimage P.first.folded.continuous) ht
  apply P.first.descend hi hu (P.second.open_side.inter P.third.open_side)
  rw [preimage_inter]
  exact hm

end Box

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
