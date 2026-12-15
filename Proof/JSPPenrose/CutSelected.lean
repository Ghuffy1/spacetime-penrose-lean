import JSPPenrose.CutRepresentation
import JSPPenrose.AMOuterMinMinimal
import JSPPenrose.AMOuterMinObstacle

/-! Equality selects a volume-maximal limiting cut with zero interior mean curvature and tensor trace, assuming only the reflected comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

variable {φ ψ : Slots d → ℝ} {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}


open EmbeddedSurface SchwarzschildGraph
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
    [T2Space T] [CompactSpace T]
    {Y : EmbeddedSurface X T} {ν : Y.UnitNormalField d}
    {σ : T → Bool} {m : ℝ} {p₀ : T}
local notation "S∞" => ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞


variable {I : Type*} [TopologicalSpace I] {t : I}
    {U : Submodule ℝ (Slots d ⊕ T ⊕ I → ℝ)} {N : Multipliers U}


open RestCorrection
open scoped RealInnerProductSpace
variable {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}
    {b : Boost} {a₀ : T → ℝ} {Z₀ : SurfaceVectorField T}

open Separation.Area
variable {X₀ I₀ : Type*} [TopologicalSpace X₀]
  [ChartedSpace (EuclideanHalfSpace 3) X₀] [IsManifold (𝓡∂ 3) ∞ X₀]
  [TopologicalSpace I₀] [CompactSpace I]
  {F₀ : Separation.TraceFamily X₀ I₀} {F : Separation.TraceFamily X I} {V₀ : I₀ → ℝ} {t₀ : I₀}
variable [ConnectedSpace X] [NoncompactSpace X]

variable {Y₁ : T → BoundaryPoint X} {σ₁ : ConnectedComponents (BoundaryPoint X) → HorizonSign}

open Parallel Velocity.Mixed

open Cuts
variable {W₁ : CompactExhaustion X}
    {F₁ : Separation.TraceFamily X (joint d e W₁)} {t₁ : joint d e W₁}


open AMOuter.Minimum

structure Selected (hb : ((𝓡∂ 3).boundary X).Nonempty) (t : joint d e W₁) : Prop where
  trace : FreeZero (jointTrace d e W₁ hb) t
  maximal : ∀ s, FreeZero (jointTrace d e W₁ hb) s → jointScore hb s ≤ jointScore hb t

variable {hb : ((𝓡∂ 3).boundary X).Nonempty}

omit [NoncompactSpace X] in
theorem Selected.free (h : Selected hb t₁) (hi : (𝓡∂ 3).IsInteriorPoint x)
    (hs : x ∈ surface d (Joint.region hb t₁)) :
    ∃ g, RegularInterface d (Joint.region hb t₁) x g ∧
      d.levelMeanCurvature g x = 0 ∧ d.levelTensorTrace g x = 0 := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  have hm := (jointTrace_interior hb t₁ hi).mpr hs
  obtain ⟨g,hg⟩ := jointTrace_interface hb t₁ hi hm
  exact ⟨g,hg,hg.minimal hi (Joint.optimal hb t₁),
    (jointTrace_at hb t₁ hi hg).symm.trans (h.trace x hi hm)⟩

theorem select_cut (W₁ : CompactExhaustion X) (hq : ‖q.momentum‖ < q.energy)
    (hd : e.HasRequiredDecay d) (hc : d.IsComplete) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition)
    (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (hθ : ∀ p : BoundaryPoint X,
      d.boundaryUnitNormal.nullExpansion (σ₁ (ConnectedComponents.mk p)) p = 0)
    (he : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass ^ 2)
    (hr : HalfInequality.{u}) :
    ∃ t : joint d e W₁, Selected hb t := by
  obtain ⟨t,h,hmax⟩ := maximal_joint hq hd hc hi hdec hb hθ he
    (Joint.area d e W₁ hb) (Joint.representation d e W₁ hb) hr
  exact ⟨t,h,hmax⟩

theorem joint_trace_rigidity (hq : ‖q.momentum‖ < q.energy)
    (hd : e.HasRequiredDecay d) (hc : d.IsComplete) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition)
    (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (hθ : ∀ p : BoundaryPoint X,
      d.boundaryUnitNormal.nullExpansion (σ₁ (ConnectedComponents.mk p)) p = 0)
    (hH : ∀ p, 0 ≤ d.boundaryUnitNormal.meanCurvature p)
    (area : d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X) = 16 * Real.pi * q.mass ^ 2)
    (he : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass ^ 2)
    (E : Included F₀ (jointTrace d e W₁ hb) V₀ t₀ t₁) (ht : FreeZero F₀ t₀)
    (hmax : ∀ s, FreeZero F₀ s → V₀ s ≤ V₀ t₀)
    (hZ : ZeroOnSeam t₁ (Joint.action d e W₁)) (hT : AtSeam d t₁ (Joint.action d e W₁))
    (hr : HalfInequality.{u}) :
    ∃ Φ, Patch.Realizes d q.mass Φ :=
  joint_rigidity hq hd hc hi hdec hb hθ hH area he E ht hmax (Joint.area d e W₁ hb)
    hZ hT (Joint.representation d e W₁ hb) hr

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
