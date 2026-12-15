import JSPPenrose.CutSectionOld

/-! A smooth representation of the two supports determines the free equations and the old boundary mean-curvature inequality. -/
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

structure Fits (hb : ((𝓡∂ 3).boundary X).Nonempty) (t : joint d e W) : Prop extends
    P.Represents hb t where
  closed_side : ∀ x, P.f x ≤ 0 ↔ x ∈ phase d (region hb t) ∪ (𝓡∂ 3).boundary X
  outside : ∀ x, 0 ≤ P.f x ↔ x ∈ phase d (region hb t)ᶜ

theorem free_equations (h : P.Fits hb t) (ht : Selected hb t) (hi : (𝓡∂ 3).IsInteriorPoint x)
    (hz : P.f x = 0) : d.levelMeanCurvature P.f x = 0 ∧ d.levelTensorTrace P.f x = 0 := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  have hm := (jointTrace_interior hb t hi).mpr (h.contact x hi hz)
  obtain ⟨g,hg⟩ := jointTrace_interface hb t hi hm
  have hr : RegularInterface d (region hb t) x P.f := by
    refine ⟨P.smooth,hz,P.reg x hz,?_,hg.negligible⟩
    have ho : IsOpen ((𝓡∂ 3).interior X) := (𝓡∂ 3).isOpen_interior (n:=∞) (by simp)
    filter_upwards [ho.mem_nhds hi] with y hy
    have hn : y ∉ (𝓡∂ 3).boundary X :=
      ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint y).mp hy
    exact ⟨(by rw [h.closed_side,mem_union,or_iff_left hn]),(h.outside y).symm⟩
  exact ⟨hr.minimal hi (Joint.optimal hb t),
    (jointTrace_at hb t hi hr).symm.trans (ht.trace x hi hm)⟩

theorem mean_nonneg (h : P.Fits hb t) (ht : Selected hb t) (z : BoundaryPoint P.Outside) :
    0 ≤ (P.data d).boundaryUnitNormal.meanCurvature z := by
  have hz := (P.boundary z.val).mp z.property
  by_cases hc : (𝓡∂ 3).IsBoundaryPoint z.val.val
  · exact P.old_mean ((h.outside _).mp hz.ge) hc
  have hi := ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mpr hc
  exact ((P.mean d z).trans (P.free_equations h ht hi hz).1).ge

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
