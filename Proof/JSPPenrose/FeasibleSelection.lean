import JSPPenrose.FeasiblePaths
import JSPPenrose.FeasibleRigidity

/-! The first selection of a maximal cut follows from the variation paths and the two geometric comparisons. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] {d : SmoothInitialData X} {e : AsymptoticEnd X}

namespace Robinson.Moments.Feasible
open Normalization Twist
variable {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)} {b : Boost}

open SchwarzschildGraph Separation
variable [T2Space X] [ConnectedSpace X]
  {T : Type*} [TopologicalSpace T] [CompactSpace T] {I : Type*}
  {U : Submodule ℝ (Slots d ⊕ T ⊕ I → ℝ)} {D : ℝ → SmoothInitialData X}
  {a : Slots d → ℝ} {θ : T → ℝ} {w : X → ℝ} {h : I → ℝ} {l : ℝ}
  {Y : T → BoundaryPoint X} {σ : ConnectedComponents (BoundaryPoint X) → HorizonSign}

attribute [local instance] cutMeasurable cutBorel
open Separation.Area
variable [TopologicalSpace I] [CompactSpace I] [Nonempty T] {F : Separation.TraceFamily X I}

theorem Paths.select [Nonempty I] (hq : ‖q.momentum‖ < q.energy)
    (A : Potential e d) (H : Paths q (restFrame q hq) A.forcing Y σ U)
    (he : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass^2)
    (hd : d.SatisfiesDominantEnergyCondition) (hdec : e.HasRequiredDecay d)
    (ham : ∀ B : SmoothInitialData X, SmoothWindow.HasOutermost B)
    (hr : HalfInequality.{u}) (hs : A.StrictIn U)
    (G : Separation.Area F) (hx : G.SliceTests U (2 * kappa q.mass)) (hv : Continuous h) :
    ∃ t, FreeZero F t ∧ ∀ y, FreeZero F y → h y ≤ h t := by
  obtain ⟨p⟩ := ‹Nonempty T›
  have hb : ((𝓡∂ 3).boundary X).Nonempty := ⟨(Y p).val,(Y p).property⟩
  have hq' : 0 < q.mass := by
    rw [← (frame_coordinates hq).1]
    exact (restFrame q hq).positive
  have hc : 0 < 2 * kappa q.mass := by rw [kappa]; positivity
  exact G.maximal hx hc (A.strong hdec (hb.mono e.boundary_subset) hs)
    (H.forbidden hq he A.forcing_pos hd hb ham hr) hv

end Robinson.Moments.Feasible

end JSPPenrose.FixedProfileJet.ExhaustionData
