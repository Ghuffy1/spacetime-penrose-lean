import JSPPenrose.NullMinkowski
import JSPPenrose.HorizonVerified

/-! The spacetime Penrose inequality with equality rigidity, allowing the empty boundary. -/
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


/-- The mass parameter selects ordinary Minkowski space at zero mass
and the smooth Kruskal extension at positive mass. Both realizations are
proper spacelike embeddings carrying both prescribed tensors. -/
def SchwarzschildRealization (d : SmoothInitialData X) (m : ℝ) : Prop :=
  (m = 0 ∧ ∃ A, Minkowski.Realizes d A) ∨ ∃ A, Patch.Realizes d m A

theorem spacetime_penrose_core (d : SmoothInitialData X) (e : AsymptoticEnd X)
    (hk : e.compactSet.Nonempty) (hc : d.IsComplete) (hd : e.HasRequiredDecay d)
    (hi : d.HasIntegrableConstraints) (hdec : d.SatisfiesDominantEnergyCondition)
    (hm : d.HasMarginalBoundary) (ho : d.HasOutermostBoundary) :
    Nonempty (ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)) ∧
    ∀ q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d),
      ‖q.momentum‖ ≤ q.energy ∧ penroseAreaRadius d.minimumSmoothEnclosingArea ≤ q.mass ∧
      (q.mass = penroseAreaRadius d.minimumSmoothEnclosingArea →
        SchwarzschildRealization d q.mass) := by
  refine ⟨e.nonempty_admCharges d hd hi,fun q => ?_⟩
  rcases ((𝓡∂ 3).boundary X).eq_empty_or_nonempty with he | hb
  · have S : NullEnd.EmptyData d e := ⟨hc,hd,hi,hk,hdec,he⟩
    rw [empty_boundary_radius d he]
    exact ⟨S.energy_bound q,invariantMass_nonneg _ _,
      fun hz => Or.inl ⟨hz,Minkowski.realize S hz⟩⟩
  obtain ⟨ht,harea,hr⟩ := (spacetime_penrose_nonempty d e hc hd hi hdec hb hm ho).2 q
  exact ⟨ht.le,harea,fun hz => Or.inr (hr hz)⟩

#print axioms spacetime_penrose_core

end JSPPenrose.FixedProfileJet.ExhaustionData
