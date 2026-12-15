import JSPPenrose.CutSectionFit
import JSPPenrose.CutSectionSign
import JSPPenrose.CutSectionSelection
import JSPPenrose.CutSectionData

/-! The represented selected exterior satisfies the signed marginal condition and the mean inequality. -/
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

theorem marginal (h : P.Fits hb t) (ht : Selected hb t) (hθ : MarginalBoundary d σ) :
    ∃ τ, MarginalBoundary (P.data d) τ := by
  obtain ⟨τ,hτ⟩ := P.signs σ
  refine ⟨τ,fun z => ?_⟩
  rw [P.expansion]
  have hz := (P.boundary z.val).mp z.property
  by_cases hc : z ∈ P.old
  · let p : BoundaryPoint X := ⟨z.val.val,hc⟩
    rw [hτ z hc]
    exact (P.old_expansion d (p := p) hz _).symm.trans (hθ p)
  have hi := ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint z.val.val).mpr hc
  obtain ⟨hm,hk⟩ := P.free_equations h ht hi hz
  rw [hm,hk,mul_zero,add_zero]

theorem level_nonempty [NoncompactSpace X] (hb : ((𝓡∂ 3).boundary X).Nonempty) : ((𝓡∂ 3).boundary P.Outside).Nonempty := by
  by_contra hn
  have hnz (x) : P.f x ≠ 0 := fun hx => hn ⟨⟨x,hx.ge⟩,(P.boundary _).mpr hx⟩
  have ho : IsOpen {x | P.f x ≤ 0} := by
    have hh : {x | P.f x ≤ 0} = {x | P.f x < 0} :=
      Set.ext fun x => (le_iff_lt_or_eq.trans (or_iff_left (hnz x)))
    rw [hh]
    exact isOpen_lt P.smooth.continuous continuous_const
  obtain ⟨x,hx⟩ := hb
  have hu := IsClopen.eq_univ ⟨P.compact.isClosed,ho⟩
    (show {x | P.f x ≤ 0}.Nonempty from ⟨x,P.nonpos hx⟩)
  have hc := P.compact
  rw [hu] at hc
  exact noncompact_univ X hc

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
