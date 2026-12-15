import JSPPenrose.HorizonWall
import JSPPenrose.CutSectionRigidity

/-! The retained exterior has connected boundary. -/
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

namespace Section
variable (P : Section X)
variable {e' : AsymptoticEnd P.Outside} {a : Set P.Outside}
  {x : X} {y : P.Outside}

attribute [local instance 3000] outsideMeasurable outsideBorel
variable {S E : Set X}

open SmoothInitialData Joint
variable {g η f : X → ℝ}
local notation "ι" => (Subtype.val : P.Outside → X)
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {W : CompactExhaustion X} [ConnectedSpace X]
    {hb : ((𝓡∂ 3).boundary X).Nonempty} {t : joint d e W}

variable {σ : ConnectedComponents (BoundaryPoint X) → HorizonSign}
    {p : BoundaryPoint X} {z : BoundaryPoint P.Outside}
open Moments

open RestCorrection
variable [NoncompactSpace X] [ConnectedSpace P.Outside]
  {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

theorem boundary_connected (h : P.Fits hb t) (ht : Selected hb t)
    (hq : ‖q.momentum‖ < q.energy) (hd : e.HasRequiredDecay d)
    (hc : d.IsComplete) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition) (hθ : MarginalBoundary d σ)
    (he : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass ^ 2)
    (hr : HalfInequality.{u}) : IsPreconnected ((𝓡∂ 3).boundary P.Outside) := by
  have hcore := hb.mono e.boundary_subset
  obtain ⟨e',q',hd',hE,hp,hm⟩ := P.charges q hd hcore
  have hk := P.level_nonempty hb
  have hc' := hk.mono e'.boundary_subset
  obtain ⟨τ,hτ⟩ := P.marginal h ht hθ
  obtain ⟨ha,hA⟩ := P.area_eq h.toRepresents hd hd' hc'
  let : SigmaCompactSpace P.Outside := e'.sigmaCompactSpace
  let : LocallyCompactSpace P.Outside := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let : NoncompactSpace P.Outside := e'.noncompactSpace_of_decay (P.data d) hd'
  let W' := CompactExhaustion.choice P.Outside
  have ho := P.only_wall hd ht h.toRepresents hA e' W' hk
  have hq' : ‖q'.momentum‖ < q'.energy := by rwa [hp,hE]
  have hm' : d.minimumSmoothEnclosingArea = 16 * Real.pi * q'.mass ^ 2 := by rwa [hm]
  let z := hk.choose
  exact wall_connected W' hq' hd' (P.complete hc) (P.integrable z hd hcore hi)
    (P.dominant hdec) hk hτ (P.mean_nonneg h ht) (ha.trans hm') (hA.trans hm') ho hr

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
