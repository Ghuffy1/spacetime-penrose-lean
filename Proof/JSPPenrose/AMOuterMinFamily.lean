import JSPPenrose.AMOuterMinTrace
import JSPPenrose.CutFamily
import JSPPenrose.VariationCommonSign

/-! Incidence, common plane and joint trace continuity on the full compact family of minimizing cuts. -/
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

open Robinson Robinson.Cuts TopologicalSpace
variable {W : CompactExhaustion M}

theorem countable_exhaustion (W : CompactExhaustion M) : SigmaCompactSpace M :=
  ⟨W,W.isCompact,W.iUnion_eq⟩

theorem second_countable (W : CompactExhaustion M) : SecondCountableTopology M := by
  let : SigmaCompactSpace M := countable_exhaustion W
  let : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M

theorem index_optimal (t : family D W) : Optimal D (Index.set t) := by
  let : SecondCountableTopology M := second_countable W
  exact (Index.minimizing t).optimal

theorem index_limit {t : family D W} {u : ℕ → family D W} (h : Tendsto u atTop (𝓝 t)) :
    BinaryLimit D (Index.set t) (Index.set ∘ u) :=
  ⟨Index.meas t,fun n => Index.meas _,Index.converge h⟩

def traceFamily (D : SmoothInitialData M) (W : CompactExhaustion M) :
    Separation.TraceFamily M (family D W) where
  surface := fun t => fullSurface D (Index.set t)
  trace := fun t => freeTrace D (Index.set t)
  incidence := by
    let : SigmaCompactSpace M := countable_exhaustion W
    let : SecondCountableTopology M := second_countable W
    apply isSeqClosed_iff_isClosed.mp
    intro x p hx hp
    have h : Tendsto (fun n => (x n).2) atTop (𝓝 p.2) := hp.snd_nhds
    exact (index_limit h).closed (fun n => index_optimal _) hp.fst_nhds hx
  shared := by
    let : SigmaCompactSpace M := countable_exhaustion W
    let : SecondCountableTopology M := second_countable W
    intro x t s hi ht hs
    exact shared_trace hi (index_optimal t) (index_optimal s)
      ((Index.minimizing t).inter_union (Index.minimizing s)).1.optimal ht hs
  regular := by
    let : SigmaCompactSpace M := countable_exhaustion W
    let : SecondCountableTopology M := second_countable W
    rw [continuousOn_iff_continuous_restrict,continuous_iff_seqContinuous]
    intro x p hx
    have h := (continuous_subtype_val.tendsto p).comp hx
    have ht : Tendsto (fun n => (x n).val.2) atTop (𝓝 p.val.2) := h.snd_nhds
    exact (index_limit ht).free_traces (index_optimal _) (fun n => index_optimal _)
      p.property h.fst_nhds (fun n => (x n).property)

theorem traceFamily_at (t : family D W) (hi : (𝓡∂ 3).IsInteriorPoint p)
    (hf : RegularInterface D (Index.set t) p f) :
    (traceFamily D W).trace t p = D.levelTensorTrace f p :=
  freeTrace_at hi hf

theorem traceFamily_ae (t : family D W) (hi : (𝓡∂ 3).IsInteriorPoint p)
    (hp : p ∈ (traceFamily D W).surface t)
    (hf : C∞ f) (hr : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) (hz : f p = 0)
    (hU : S ∈ 𝓝 p) (ho : IsOpen S) (ha : ∀ᵐ z ∂D.volume.restrict S, z ∈ Index.set t ↔ f z ≤ 0) :
    (traceFamily D W).trace t p = D.levelTensorTrace f p := by
  let : SigmaCompactSpace M := countable_exhaustion W
  exact (index_optimal t).freeTrace_ae hi hp hf hr hz hU ho ha

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
