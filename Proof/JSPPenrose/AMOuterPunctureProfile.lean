import JSPPenrose.AMOuterPunctureSection
import JSPPenrose.AMOuterPunctureSeed

/-! Small conformal excisions on the boundaryless asymptotically flat manifold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open SmoothInitialData RestCorrection Robinson
variable {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

namespace NullEnd
open Cuts
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

open scoped Matrix.Norms.Elementwise RealInnerProductSpace
variable {c : SmoothCoordinateChart X} {f g : X → ℝ} {p : X} {x y z : SpatialPoint}
    {s t r a : ℝ}
local notation "V" => SpatialPoint
local notation "I₃" => (𝓡∂ 3)
local notation "I₁" => 𝓘(ℝ,ℝ)

theorem profile [ConnectedSpace X] (d : SmoothInitialData X) (e : AsymptoticEnd X)
    (he : (I₃).boundary X = ∅) : Nonempty (BallProfile d) := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  have hi (p : X) : (I₃).IsInteriorPoint p := by
    apply ((I₃).isInteriorPoint_iff_not_isBoundaryPoint p).mpr
    exact fun h => (show p ∈ (∅ : Set X) from he.subset h).elim
  obtain ⟨c,hc,_,hm⟩ := Puncture.centered d (hi (Classical.arbitrary X))
  obtain ⟨g,hg⟩ := Puncture.seed_exists hc hm
  exact hg.profile hi

end NullEnd
end JSPPenrose.FixedProfileJet.ExhaustionData
