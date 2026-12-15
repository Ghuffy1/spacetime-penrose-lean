import JSPPenrose.BrayHalfEndMetric
import JSPPenrose.BrayHalfLayerLimit

/-! Exact locality of the end interpolation away from its chart band. -/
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

local instance BrayHalfEndLocalityMeas : MeasurableSpace M := borel M
local instance BrayHalfEndLocalityBorel : BorelSpace M := ⟨rfl⟩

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


def unchanged (c : SmoothCoordinateChart M) (R : ℝ) :=
  _root_.interior (chartOuterTail c (R*(5/8)))ᶜ

theorem unchanged_near (he : Tail U c a) (ha : a ≤ R/2)
    (hp : p ∉ chartOuterTail c (R/2)) : p ∈ unchanged c R :=
  mem_interior_iff_mem_nhds.mpr (he.guard ha (by linarith only [he.positive,ha]) hp)

theorem unchanged_value (D : SmoothInitialData M) (he : Tail U c a) (ha : a ≤ R/2)
    (hp : p ∈ unchanged c R) : (flatEnd D he ha).metric.inner p = D.metric.inner p :=
  inner_value D (by linarith only [he.positive,ha]) (interior_subset hp)

def patch (D : SmoothInitialData M) (he : Tail U c a) (ha : a ≤ R/2) :
    CommonPatch (flatEnd D he ha) D where
  map := OpenPartialHomeomorph.ofSet (unchanged c R) isOpen_interior
  smooth := contMDiff_id.contMDiffOn
  back := contMDiff_id.contMDiffOn
  metric p hp v w := by
    change (flatEnd D he ha).metric.inner p
      (mfderiv I₃ I₃ id p v) (mfderiv I₃ I₃ id p w) = _
    rw [unchanged_value D he ha hp,mfderiv_id]
    rfl
  tensor p hp v w := by
    change D.secondFundamentalForm p
      (mfderiv I₃ I₃ id p v) (mfderiv I₃ I₃ id p w) = _
    rw [mfderiv_id]
    rfl

theorem near_match (D : SmoothInitialData M) (he : Tail U c a) (ha : a ≤ R/2)
    (hm : MeasurableSet W) (hw : Disjoint W (chartOuterTail c (R/2))) :
    Match (patch D he ha) W W := by
  have hs : W ⊆ unchanged c R := fun _ hx =>
    unchanged_near he ha (fun ht => disjoint_left.mp hw hx ht)
  exact ⟨hs,hs,fun _ hx => hx,fun _ hx => hx,hm,hm⟩

variable [T2Space M] [SigmaCompactSpace M]

theorem same_core (D : SmoothInitialData M) (he : Tail U c a) (ha : a ≤ R/2)
    (hi : ∀ p : M, (I₃).IsInteriorPoint p) (ho : IsOpen U)
    (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f) :
    coreEnergy (flatEnd D he ha) U c (R/2) f = coreEnergy D U c (R/2) f :=
  ((near_match D he ha (ho.measurableSet.diff (tail_open c _).measurableSet)
    disjoint_sdiff_left).energy hi hi hf hf (fun _ _ => EventuallyEq.rfl)).2

theorem same_volume (D : SmoothInitialData M) (he : Tail U c a) (ha : a ≤ R/2)
    (hi : ∀ p : M, (I₃).IsInteriorPoint p) (ho : IsOpen U) :
    (flatEnd D he ha).volume (frontier U) = D.volume (frontier U) := by
  have hd : Disjoint (frontier U) (chartOuterTail c (R/2)) :=
    disjoint_left.mpr fun _ hx hy => hx.2 (ho.interior_eq.ge ((he.mono ha).inside hy))
  have hv := (near_match D he ha isClosed_frontier.measurableSet hd).volume hi hi
  change Measure.map id ((flatEnd D he ha).volume.restrict (frontier U)) =
    D.volume.restrict (frontier U) at hv
  rw [Measure.map_id] at hv
  simpa only [Measure.restrict_apply_univ] using congrArg (fun μ : Measure M => μ univ) hv

end Interpolation
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
