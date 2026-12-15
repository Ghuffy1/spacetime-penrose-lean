import JSPPenrose.AMOuterNumerical
import JSPPenrose.FeasiblePaths

/-! Exclusion of a strict improving perturbation using only the reflected Riemannian comparison. -/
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

theorem support_from_half (b : Boost) (ht : StrictTimelike d e q)
    (hr : HalfInequality.{u}) :
    penroseAreaRadius d.minimumSmoothEnclosingArea ≤ supportEnergy b q := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  have h := (AMOuter.generic_searches e).prepares
  apply le_trans _ (support_ge b ht.timelike)
  exact (replaces_strict_ends e d q ht).of_rest_bound ht.decay
    (ht.boundary.mono e.boundary_subset) fun D E hD => (h D E hD).of_half_inequality hr


theorem Paths.forbidden_from_half (hq : ‖q.momentum‖ < q.energy)
    (H : Paths q (restFrame q hq) w Y σ U)
    (he : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass^2)
    (hw : ∀ x, 0 < w x) (hd : d.SatisfiesDominantEnergyCondition)
    (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (hr : HalfInequality.{u}) : Forbidden U := by
  intro f hf
  obtain ⟨D,a,θ,h,l,P,rfl⟩ := H f hf
  rintro ⟨ε,hε,hp⟩
  have ha : Positive a := ⟨ε,hε,fun z => hp (.inl z)⟩
  have hθ : Positive θ := ⟨ε,hε,fun z => hp (.inr (.inl z))⟩
  have hm : 0 < q.mass := by
    rw [← (frame_coordinates hq).1]
    exact (restFrame q hq).positive
  have he' : (D 0).minimumSmoothEnclosingArea = 16 * Real.pi * q.mass^2 := by
    rw [P.constraint.initial,he]
  apply no_positive hm he' P.area _ ⟨ε,hε,fun z => hp (.inr (.inr z))⟩
  filter_upwards [P.constraint.global P.exterior hw ha hd,P.expansion.trapped hθ,P.admissible]
    with s h1 h2 h3
  obtain ⟨hc,hd',hi,q',ht,heq⟩ := h3
  have hh : StrictTimelike (D s) e q' := ⟨hb,hc,hd',hi,h1,⟨σ,h2⟩,ht⟩
  simpa only [heq,support_eq hq] using support_from_half (restFrame q hq) hh hr


end Robinson.Moments.Feasible

end JSPPenrose.FixedProfileJet.ExhaustionData
