import JSPPenrose.AMOuterHopfOpen
import JSPPenrose.AMOuterHopfMean

/-! The exterior support of a minimizing zero-trace cut meets whole marginal boundary components. Those components have nonnegative inward mean curvature. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 370000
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

open Robinson.Cuts

def ZeroTrace (D : SmoothInitialData M) (E : Set M) : Prop :=
  ∀ p ∈ (𝓡∂ 3).interior M, p ∈ surface D E → freeTrace D E p = 0

def MarginalBoundary (D : SmoothInitialData M)
    (B : ConnectedComponents (BoundaryPoint M) → HorizonSign) : Prop :=
  ∀ z : BoundaryPoint M, D.boundaryUnitNormal.nullExpansion (B (ConnectedComponents.mk z)) z = 0

def exposed (D : SmoothInitialData M) (E : Set M) : Set (BoundaryPoint M) :=
  Subtype.val ⁻¹' phase D Eᶜ

variable {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}

theorem exposed_near (e : AsymptoticEnd M) (h : Minimizer D E) (hz : ZeroTrace D E)
    (hb : MarginalBoundary D B) (hp : p ∈ phase D Eᶜ) (he : p ∈ (𝓡∂ 3).boundary M) :
    ∀ᶠ y in 𝓝 p, y ∈ (𝓡∂ 3).boundary M → y ∈ phase D Eᶜ := by
  let : SecondCountableTopology M := e.secondCountableTopology
  let : SigmaCompactSpace M := e.sigmaCompactSpace
  exact Hopf.contact_open hb (phase_closed D _) (h.optimal.free_barriers hz).2
    (edge_exterior e h) hp univ_mem he

theorem exposed_clopen (e : AsymptoticEnd M) (h : Minimizer D E) (hz : ZeroTrace D E)
    (hb : MarginalBoundary D B) : IsClopen (exposed D E) := by
  refine ⟨(phase_closed D Eᶜ).preimage continuous_subtype_val,isOpen_iff_mem_nhds.mpr ?_⟩
  intro z hz'
  exact ((continuous_subtype_val.tendsto z).eventually
    (exposed_near e h hz hb hz' z.property)).mono fun y hy => hy y.property

theorem exposed_component (e : AsymptoticEnd M) (h : Minimizer D E) (hz : ZeroTrace D E)
    (hb : MarginalBoundary D B) (z : BoundaryPoint M) (he : z ∈ exposed D E) :
    connectedComponent z ⊆ exposed D E :=
  (exposed_clopen e h hz hb).connectedComponent_subset he

theorem exposed_marginal (e : AsymptoticEnd M) (h : Minimizer D E)
    (hb : MarginalBoundary D B) (z : BoundaryPoint M) (he : z ∈ exposed D E)
    (hf : BoundaryHeight D f) :
    0 ≤ D.levelMeanCurvature f z.val ∧
      signedLevel D (B (ConnectedComponents.mk z)).factor f z.val = 0 := by
  refine ⟨obstacle_mean e h z he hf,?_⟩
  exact (hf.expansion z _).symm.trans (hb z)

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
