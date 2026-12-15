import JSPPenrose.AMOuterDoubleRigidity
import JSPPenrose.AMOuterOuterSign

/-! The nonempty-boundary theorem needs outermostness solely to rule out a
connected doubly marginal enclosing surface in the equality case. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData

open Manifold Set Robinson
open scoped Topology ContDiff Manifold

universe u

theorem spacetime_penrose_nonempty_of_no_double
    {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    (d : SmoothInitialData X) (e : AsymptoticEnd X)
    (hc : d.IsComplete) (hd : e.HasRequiredDecay d) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition) (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (hm : d.HasMarginalBoundary) (ho : ¬ Cuts.DoubleEnclosure d e) :
    Nonempty (ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)) ∧
    ∀ q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d),
      ‖q.momentum‖ < q.energy ∧ penroseAreaRadius d.minimumSmoothEnclosingArea ≤ q.mass ∧
      (q.mass = penroseAreaRadius d.minimumSmoothEnclosingArea →
        ∃ Φ, Patch.Realizes d q.mass Φ) := by
  obtain ⟨h,hq⟩ := spacetime_penrose_nonempty_or_double d e hc hd hi hdec hb hm
  refine ⟨h,fun q => ?_⟩
  obtain ⟨ht,hA,hr⟩ := hq q
  exact ⟨ht,hA,fun he => (hr he).resolve_right ho⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
