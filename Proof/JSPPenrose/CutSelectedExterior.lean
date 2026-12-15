import JSPPenrose.CutSectionRigidity
import JSPPenrose.AMOuterSelectedSection
import JSPPenrose.AMOuterSelectedConnected
import JSPPenrose.CutEscapeCompact

/-! Schwarzschild realization on a selected connected exterior, without a separate regularity, compactness or area hypothesis on minimizing cuts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
namespace Robinson.Cuts
open AMOuter.Minimum WallExterior
open scoped Classical
variable {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {e : AsymptoticEnd X}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

open Moments RestCorrection SmoothInitialData
variable [ConnectedSpace X]
    {W : CompactExhaustion X} {t : joint d e W}
    {σ : ConnectedComponents (BoundaryPoint X) → HorizonSign}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

theorem fitted (hd : e.HasRequiredDecay d) (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (hθ : MarginalBoundary d σ) (ht : Selected hb t) :
    ∃ P : Section X, P.Fits hb t ∧ ConnectedSpace P.Outside := by
  have hc := Escape.compact_phase hd (hb.mono e.boundary_subset) (Joint.minimum hb t)
  obtain ⟨P,hp,ha,ho⟩ := selected_section σ hθ hb t ht hc
  have h : P.Fits hb t := ⟨hp,ha,ho⟩
  exact ⟨P,h,P.selected_connected h hd⟩

theorem selected_exterior (W : CompactExhaustion X)
    (hq : ‖q.momentum‖ < q.energy) (hd : e.HasRequiredDecay d)
    (hc : d.IsComplete) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition)
    (hb : ((𝓡∂ 3).boundary X).Nonempty) (hθ : MarginalBoundary d σ)
    (he : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass ^ 2)
    (hr : HalfInequality.{u}) :
    ∃ (t : joint d e W) (P : Section X), Selected hb t ∧ P.Fits hb t ∧
      ConnectedSpace P.Outside ∧ ∃ Φ, Patch.Realizes (P.data d) q.mass Φ := by
  let : NoncompactSpace X := e.noncompactSpace_of_decay d hd
  obtain ⟨t,ht⟩ := select_cut W hq hd hc hi hdec hb hθ he hr
  obtain ⟨P,h,hc'⟩ := fitted hd hb hθ ht
  exact ⟨t,P,ht,h,hc',P.rigidity h ht hq hd hc hi hdec hθ he hr⟩

end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
