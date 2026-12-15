import JSPPenrose.AMOuterPunctureProfile
import JSPPenrose.NullEnergy
import JSPPenrose.BrayHalfInequality

/-! The causal ADM bound on complete data with one end and no boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open SmoothInitialData RestCorrection Robinson
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

namespace NullEnd
open Cuts
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)


theorem positive (he : (𝓡∂ 3).boundary X = ∅) (hk : e.compactSet.Nonempty) :
    ChargesPositive e := by
  exact positive_of_balls he hk (fun D _ => profile D e he) BrayHalf.half_inequality

end NullEnd

end JSPPenrose.FixedProfileJet.ExhaustionData
