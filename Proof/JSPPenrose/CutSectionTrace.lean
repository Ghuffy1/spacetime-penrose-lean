import JSPPenrose.CutSectionPhase
import JSPPenrose.CutSectionFields
import JSPPenrose.CutSelected

/-! The common tangent trace at a free point of a lifted minimizing cut is the one computed in the exterior. -/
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

attribute [local instance 3000] outsideMeasurable outsideBorel

variable {W : CompactExhaustion X} {Z : CompactExhaustion P.Outside}
    [ConnectedSpace X] [ConnectedSpace P.Outside]
    {hb : ((𝓡∂ 3).boundary X).Nonempty} {hk : ((𝓡∂ 3).boundary P.Outside).Nonempty}
    {t : joint d e W} {s : joint (P.data d) e' Z}
open Moments

open Separation Separation.Area
variable {u : joint d e W}

theorem trace_pos (he : Joint.region hb u =ᵐ[d.volume] P.fill (Joint.region hk s))
    (hy : 0 < P.f y.val) (hp : y.val ∈ (jointTrace d e W hb).surface u) :
    (jointTrace d e W hb).trace u y.val =
      (jointTrace (P.data d) e' Z hk).trace s y := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  have hi := P.side.pos y hy
  have hi' := (P.positive y).mpr hy
  have hp' := (jointTrace_interior hk s hi').mpr
    (P.surface_of_pos e' hy (Joint.measurable hk s) he ((jointTrace_interior hb u hi).mp hp))
  obtain ⟨g,hg⟩ := jointTrace_interface hb u hi hp
  obtain ⟨U,hU,ho,ha⟩ := hg.representative (Joint.measurable hb u)
  let V := U ∩ {x | 0 < P.f x}
  have hv : IsOpen V := ho.inter (isOpen_lt continuous_const P.smooth.continuous)
  have hv' : IsOpen ((Subtype.val : P.Outside → X) ⁻¹' V) := hv.preimage continuous_subtype_val
  have hV : (Subtype.val : P.Outside → X) ⁻¹' V ∈ 𝓝 y :=
    hv'.mem_nhds ⟨mem_of_mem_nhds hU,hy⟩
  rw [jointTrace_at hb u hi hg,← P.trace d hg.smooth y]
  apply Eq.symm
  refine jointTrace_ae hk s hi' hp' (hg.smooth.comp P.incl)
    (P.deriv hg.smooth y hg.regular) hg.zero hV hv' ?_
  rw [ae_restrict_iff' ho.measurableSet] at ha
  rw [ae_restrict_iff' hv'.measurableSet]
  have ht : ∀ᵐ x ∂d.volume, x ∈ V →
      (x ∈ P.fill (Joint.region hk s) ↔ g x ≤ 0) := by
    filter_upwards [he,ha] with x hx h₀
    intro hx'
    exact hx.symm.trans (h₀ hx'.1)
  filter_upwards [P.ae d e' ht] with z hz
  intro h
  exact (P.filled (Joint.region hk s) (y := z) h.2).symm.trans (hz h)

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
