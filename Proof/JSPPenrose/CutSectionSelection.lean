import JSPPenrose.CutSectionScore
import JSPPenrose.CutSectionTrace
import JSPPenrose.CutWallRigidity

/-! A second free-zero cut in the exterior lifts to an original free-zero cut. Maximality forces it to be the wall. -/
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

theorem lift_free (ht : Selected hb t) (h : P.Represents hb t)
    (he : Joint.region hb u =ᵐ[d.volume] P.fill (Joint.region hk s))
    (hs : FreeZero (jointTrace (P.data d) e' Z hk) s) :
    FreeZero (jointTrace d e W hb) u := by
  intro x hi hx
  rcases lt_trichotomy (P.f x) 0 with hn|hz|hp
  · have hc : x ∈ phase d (Joint.region hb u)ᶜ :=
      ((jointTrace_interior hb u hi).mp hx).2
    rw [phase_congr d he.compl] at hc
    have hh := hc {z | P.f z < 0}
      ((isOpen_lt P.smooth.continuous continuous_const).mem_nhds hn)
    have hnul : {z | P.f z < 0} ∩ (P.fill (Joint.region hk s))ᶜ = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun z hz => hz.2 (Or.inl (show P.f z ≤ 0 from le_of_lt hz.1))
    rw [hnul,measure_empty] at hh
    exact (lt_irrefl _ hh).elim
  · have hm := (jointTrace_interior hb t hi).mpr (h.contact x hi hz)
    exact ((jointTrace d e W hb).shared hi hx hm).trans (ht.trace x hi hm)
  · let y : P.Outside := ⟨x,hp.le⟩
    have hi' := (P.positive y).mpr hp
    have hy := (jointTrace_interior hk s hi').mpr
      (P.surface_of_pos e' (y := y) hp (Joint.measurable hk s) he
        ((jointTrace_interior hb u hi).mp hx))
    exact (P.trace_pos (y := y) he hp hx).trans (hs y hi' hy)

theorem only_wall (hd : e.HasRequiredDecay d) (ht : Selected hb t) (h : P.Represents hb t)
    (ha : (P.data d).minimumSmoothEnclosingArea = d.minimumSmoothEnclosingArea)
    (e' : AsymptoticEnd P.Outside) (Z : CompactExhaustion P.Outside)
    (hk : ((𝓡∂ 3).boundary P.Outside).Nonempty) :
    OnlyWall (P.data d) e' Z hk := by
  intro s hs
  obtain ⟨u,he⟩ := P.lift W hd ha hb hk s
  exact P.no_gain h he (ht.maximal u (P.lift_free ht h he hs))

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
