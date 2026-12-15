import JSPPenrose.PenroseCore
import JSPPenrose.AMOuterNoDouble
import JSPPenrose.AMOuterOneEnd

/-! The one-ended inequality and rigidity even under the weaker connected enclosure test. -/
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

theorem spacetime_penrose_connected_test (d : SmoothInitialData X) (e : AsymptoticEnd X)
    (h₁ : HasOneEnd X) (hc : d.IsComplete) (hd : e.HasRequiredDecay d)
    (hi : d.HasIntegrableConstraints) (hdec : d.SatisfiesDominantEnergyCondition)
    (hm : d.HasMarginalBoundary) (ho : d.NoConnectedWeaklyTrappedEndEnclosure e) :
    Nonempty (ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)) ∧
    ∀ q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d),
      ‖q.momentum‖ ≤ q.energy ∧ penroseAreaRadius d.minimumSmoothEnclosingArea ≤ q.mass ∧
      (q.mass = penroseAreaRadius d.minimumSmoothEnclosingArea →
        SchwarzschildRealization d q.mass) := by
  refine ⟨e.nonempty_admCharges d hd hi,fun q => ?_⟩
  rcases ((𝓡∂ 3).boundary X).eq_empty_or_nonempty with he | hb
  · have S : NullEnd.EmptyData d e := ⟨hc,hd,hi,e.compactSet_nonempty_of_hasOneEnd h₁,hdec,he⟩
    rw [empty_boundary_radius d he]
    exact ⟨S.energy_bound q,invariantMass_nonneg _ _,
      fun hz => Or.inl ⟨hz,Minkowski.realize S hz⟩⟩
  obtain ⟨ht,harea,hr⟩ := (spacetime_penrose_nonempty_of_no_double d e hc hd hi hdec hb hm ho.no_double).2 q
  exact ⟨ht.le,harea,fun hz => Or.inr (hr hz)⟩

theorem spacetime_penrose_uniform (d : SmoothInitialData X) (e : AsymptoticEnd X)
    (h₁ : HasOneEnd X) (hc : d.IsComplete) (hd : e.HasRequiredDecay d)
    (hi : d.HasIntegrableConstraints) (hdec : d.SatisfiesDominantEnergyCondition)
    (hm : d.HasMarginalBoundary) (ho : d.HasUniformOutermostBoundary) :
    Nonempty (ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)) ∧
    ∀ q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d),
      ‖q.momentum‖ ≤ q.energy ∧ penroseAreaRadius d.minimumSmoothEnclosingArea ≤ q.mass ∧
      (q.mass = penroseAreaRadius d.minimumSmoothEnclosingArea →
        SchwarzschildRealization d q.mass) := by
  exact spacetime_penrose_connected_test d e h₁ hc hd hi hdec hm (ho.connected e)

#print axioms spacetime_penrose_uniform

end JSPPenrose.FixedProfileJet.ExhaustionData
