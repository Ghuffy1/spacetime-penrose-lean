import JSPPenrose.BrayHalfEndLocality

/-! The end interpolation preserves a reflection supported inside a fixed compact core. -/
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

local instance BrayHalfEndFoldMeas : MeasurableSpace M := borel M
local instance BrayHalfEndFoldBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}

namespace Interpolation
open CoordinateInitialData


def fold (A : BrayFold D U) (he : Tail U c a) (ha : a ≤ R/2)
    (hd : Disjoint A.O (chartOuterTail c a)) :
    BrayFold (flatEnd D he ha) U where
  O := A.O
  R := A.R
  open_side := A.open_side
  seed := A.seed
  side_interior := A.side_interior
  open_room := A.open_room
  interior := A.interior
  front := A.front
  stable := A.stable
  twice := A.twice
  fixed := A.fixed
  positive := A.positive
  smooth := A.smooth
  agreement p hp := by
    have hh (x : M) (hx : x ∈ A.O) : (flatEnd D he ha).metric.inner x = D.metric.inner x :=
      unchanged_value D he ha (unchanged_near he ha
        (fun ht => disjoint_left.mp hd hx (tail_mono c ha ht)))
    refine ⟨(A.agreement _ hp).1,fun v w => ?_⟩
    rw [hh _ hp,hh _ (A.stable hp)]
    exact (A.agreement _ hp).2 v w

variable [T2Space M] [SigmaCompactSpace M]

theorem pair (A : BrayFold D U) (he : Tail U c a) (ha : a ≤ R/2)
    (hd : Disjoint A.O (chartOuterTail c a))
    (hi : ∀ p : M, (I₃).IsInteriorPoint p) (hn : D.volume (frontier U) = 0)
    (hz : ∀ p, D.secondFundamentalForm p = 0) :
    ∃ f g, ShellPair (flatEnd D he ha) U c R f g := by
  have hr : a < R := by linarith only [he.positive,ha]
  have hvol := (same_volume D he ha hi A.open_side).trans hn
  have ha' : Disjoint (fold A he ha hd).O (chartOuterTail c R) :=
    hd.mono_right (tail_mono c hr.le)
  exact Cylindrical.shell_pair (A:=fold A he ha hd) hi hvol he hr ha' (axis_flat D he ha hz)

end Interpolation
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
