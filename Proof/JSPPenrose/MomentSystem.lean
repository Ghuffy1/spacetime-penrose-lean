import JSPPenrose.MomentOrder
import JSPPenrose.MomentDual

/-! Smoothness of the active multiplier components once the two local variation laws hold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Local
open Patch
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 140000
local notation "E" => SpatialPoint
local notation "J" => SpatialIndex
local notation "Half" => Set.range (𝓡∂ 3)
local notation "Ω" => interior (Set.range (𝓡∂ 3))
variable {o : X} {z : E} {u v : E → ℝ} {i j k : J}
local notation "C" => extChartAt (𝓡∂ 3) o
local notation "D" => fderiv ℝ

namespace Window
variable (P : Window o)


def shiftLaw (P : Window o) (M : Separation.State (Slots d)) (w : X → ℝ) :=
  JetRegularity.SymmetricLaw basis (P.response M w) (C o) Ω

def lapseLaw (P : Window o) (M : Separation.State (Slots d)) (w : X → ℝ) :=
  JetRegularity.HessianLaw basis (P.response M w) (C o) Ω

theorem represented (hw : C∞ w) (hpos : ∀ x, 0 < w x) (h : P.shiftLaw M w) (h' : P.lapseLaw M w) :
    JetRegularity.SmoothActions (P.response M w) (C o) Ω := by
  have : CompactSpace (↥(tsupport P.χ)) := isCompact_iff_compactSpace.mp P.compact
  have hc : C o ∈ closure Ω := (𝓡∂ 3).range_subset_closure_interior
    (extChartAt_target_subset_range o (mem_extChartAt_target o))
  exact JetRegularity.symmetric_regularity (l := coord)
    (fun i => (P.actions M hw hpos i).some) h h' decompose isOpen_interior
    (𝓡∂ 3).convex_range.interior hc

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
