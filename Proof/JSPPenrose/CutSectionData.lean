import JSPPenrose.CutSectionTransport
import JSPPenrose.WallExteriorIntegrability
import JSPPenrose.WallExteriorCompleteness

/-! The exterior inherits the constraints, completeness, decay and ADM vector from the original end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum WallExterior
open scoped Classical
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {e : AsymptoticEnd X}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace Section
variable (P : Section X)
variable {e' : AsymptoticEnd P.Outside} {a : Set P.Outside}
  {x : X} {y : P.Outside}

theorem complete (hc : d.IsComplete) : (P.data d).IsComplete :=
  restrictedData_complete P.f P.smooth P.side P.reg d P.level hc

theorem dominant (h : d.SatisfiesDominantEnergyCondition) :
    (P.data d).SatisfiesDominantEnergyCondition :=
  satisfiesDominantEnergyCondition_of_on_retained P.f P.smooth P.side P.reg d P.level
    (fun x _ => h x)

variable [ConnectedSpace X]
  {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

theorem integrable (y : P.Outside) (hd : e.HasRequiredDecay d)
    (hk : e.compactSet.Nonempty) (hi : d.HasIntegrableConstraints) :
    (P.data d).HasIntegrableConstraints := by
  obtain ⟨r,hr,hc,ht⟩ := e.exists_trim_avoiding_compact d hd hk P.compact
  let a := e.trim r hr hc
  have hp : ∀ x ∈ a.chart.source, 0 < P.f x := by
    intro x hx
    rw [a.chart_source] at hx
    exact lt_of_not_ge (fun h => hx (ht h))
  exact liftedEnd_hasIntegrableConstraints P.f P.smooth P.side P.reg y a hp d P.level hi

theorem charges (q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d))
    (hd : e.HasRequiredDecay d) (hk : e.compactSet.Nonempty) :
    ∃ (a : AsymptoticEnd P.Outside)
      (q' : ADMCharges (a.metricInCoordinates (P.data d)) (a.tensorInCoordinates (P.data d))),
      a.HasRequiredDecay (P.data d) ∧ q'.energy = q.energy ∧
      q'.momentum = q.momentum ∧ q'.mass = q.mass := by
  obtain ⟨a,ha,-,q',hq⟩ := exists_liftedEnd_avoiding_compact P.f P.smooth P.side P.reg
    d e hd hk _ P.compact (fun _ h => lt_of_not_ge h) P.level q
  exact ⟨a,q',ha,hq⟩

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
