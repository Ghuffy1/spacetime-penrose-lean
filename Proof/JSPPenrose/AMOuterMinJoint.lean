import JSPPenrose.AMOuterMinFamily
import JSPPenrose.CutJointRigidity

/-! Trace family pulled back to the joint compactification of minimizers and first variations. -/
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

open Robinson Robinson.Cuts Robinson.Moments TopologicalSpace

def pullFamily {I J : Type*} [TopologicalSpace I] [TopologicalSpace J]
    (F : Separation.TraceFamily M I) (proj : J → I) (hproj : Continuous proj) :
    Separation.TraceFamily M J where
  surface := F.surface ∘ proj
  trace := F.trace ∘ proj
  incidence := by
    let P := fun z : M × J => (z.1,proj z.2)
    have hp : Continuous P := continuous_fst.prodMk (hproj.comp continuous_snd)
    exact F.incidence.preimage hp
  shared := fun hi ht hs => F.shared hi ht hs
  regular := by
    let P := fun z : M × J => (z.1,proj z.2)
    have hp : Continuous P := continuous_fst.prodMk (hproj.comp continuous_snd)
    exact F.regular.comp hp.continuousOn (fun _ h => h)

variable [ConnectedSpace M] {W : CompactExhaustion M} {e : AsymptoticEnd M}

theorem jointIndex_continuous (hb : ((𝓡∂ 3).boundary M).Nonempty) :
    Continuous (JointIndex (d:=D) (e:=e) (W₁:=W) hb) :=
  (continuous_fst.comp continuous_subtype_val).subtype_mk (fun t => Joint.limits_record t hb)

def jointTrace (D : SmoothInitialData M) (e : AsymptoticEnd M) (W : CompactExhaustion M)
    (hb : ((𝓡∂ 3).boundary M).Nonempty) : Separation.TraceFamily M (joint D e W) :=
  pullFamily (traceFamily D W) (JointIndex hb) (jointIndex_continuous hb)

variable (hb : ((𝓡∂ 3).boundary M).Nonempty) (t : joint D e W)

theorem jointTrace_surface : (jointTrace D e W hb).surface t =
    surface D (Index.set (JointIndex hb t)) ∪ (𝓡∂ 3).boundary M := rfl

theorem jointTrace_interior (hi : (𝓡∂ 3).IsInteriorPoint p) :
    p ∈ (jointTrace D e W hb).surface t ↔ p ∈ surface D (Index.set (JointIndex hb t)) :=
  fullSurface_iff hi

theorem jointTrace_interface (hi : (𝓡∂ 3).IsInteriorPoint p)
    (hp : p ∈ (jointTrace D e W hb).surface t) :
    ∃ f, RegularInterface D (Index.set (JointIndex hb t)) p f := by
  let : SigmaCompactSpace M := countable_exhaustion W
  exact (index_optimal _).interface hi ((jointTrace_interior hb t hi).mp hp)

theorem jointTrace_at (hi : (𝓡∂ 3).IsInteriorPoint p)
    (hf : RegularInterface D (Index.set (JointIndex hb t)) p f) :
    (jointTrace D e W hb).trace t p = D.levelTensorTrace f p :=
  traceFamily_at _ hi hf

theorem jointTrace_ae (hi : (𝓡∂ 3).IsInteriorPoint p)
    (hp : p ∈ (jointTrace D e W hb).surface t)
    (hf : C∞ f) (hr : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) (hz : f p = 0)
    (hU : S ∈ 𝓝 p) (ho : IsOpen S)
    (ha : ∀ᵐ z ∂D.volume.restrict S, z ∈ Index.set (JointIndex hb t) ↔ f z ≤ 0) :
    (jointTrace D e W hb).trace t p = D.levelTensorTrace f p :=
  traceFamily_ae (JointIndex hb t) hi hp hf hr hz hU ho ha

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
