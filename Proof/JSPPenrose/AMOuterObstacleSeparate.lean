import JSPPenrose.AMOuterWallInside
import JSPPenrose.AMOuterWallSeparate

/-! The free interface and the physical boundary are disjoint. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

open Wall Robinson.Cuts

theorem boundary_free (e : AsymptoticEnd M) (hm : Minimizer D E)
    (hz : ZeroTrace D E) {σ : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    (hb : MarginalBoundary D σ) :
    Disjoint ((𝓡∂ 3).boundary M) (surface D E) := by
  let : SecondCountableTopology M := e.secondCountableTopology
  let : SigmaCompactSpace M := e.sigmaCompactSpace
  apply disjoint_left.mpr
  intro p hp hs
  obtain ⟨S,hS,ho,G,κ,ht⟩ := inside_trials e hm hz hb ⟨p,hp⟩ hs.2
  have he := Hopf.contact_open hb (phase_closed D E) (hm.optimal.free_barriers hz).1
    (ht.edge ho) hs.1 hS hp
  have he' := exposed_near e hm hz hb hs.2 hp
  obtain ⟨R,hR,hu⟩ := patch_near (⟨p,hp⟩ : BoundaryPoint M)
    (inter_mem hS (inter_mem he he'))
  exact Wall.separate hR e hm ht (fun _ h => (hu h).1)
    (fun _ h => (hu h).2.1) (fun _ h => (hu h).2.2)

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
