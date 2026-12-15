import JSPPenrose.HorizonPenrose
import JSPPenrose.BrayHalfInequality

/-! The spacetime Penrose inequality and original exterior rigidity with nonempty boundary. -/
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

theorem spacetime_penrose_nonempty (d : SmoothInitialData X) (e : AsymptoticEnd X)
    (hc : d.IsComplete) (hd : e.HasRequiredDecay d) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition) (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (hm : d.HasMarginalBoundary) (ho : d.HasOutermostBoundary) :
    Nonempty (ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)) ∧
    ∀ q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d),
      ‖q.momentum‖ < q.energy ∧ penroseAreaRadius d.minimumSmoothEnclosingArea ≤ q.mass ∧
      (q.mass = penroseAreaRadius d.minimumSmoothEnclosingArea →
        ∃ Φ, Patch.Realizes d q.mass Φ) := by
  exact spacetime_penrose_nonempty_of_half d e hc hd hi hdec hb hm ho BrayHalf.half_inequality

#print axioms spacetime_penrose_nonempty

end JSPPenrose.FixedProfileJet.ExhaustionData
