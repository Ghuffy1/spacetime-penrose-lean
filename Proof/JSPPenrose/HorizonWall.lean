import JSPPenrose.HorizonMixed
import JSPPenrose.CutWallRigidity

/-! When every free minimizing cut lies on the original boundary, that boundary is connected in the equality case. -/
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

theorem wall_connected (W₁ : CompactExhaustion X) (hq : ‖q.momentum‖ < q.energy)
    (hd : e.HasRequiredDecay d) (hc : d.IsComplete) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition)
    (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (hθ : ∀ p : BoundaryPoint X,
      d.boundaryUnitNormal.nullExpansion (σ₁ (ConnectedComponents.mk p)) p = 0)
    (hH : ∀ p, 0 ≤ d.boundaryUnitNormal.meanCurvature p)
    (area : d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X) = 16 * Real.pi * q.mass ^ 2)
    (he : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass ^ 2)
    (honly : OnlyWall d e W₁ hb)
    (hr : HalfInequality.{u}) :
    IsPreconnected ((𝓡∂ 3).boundary X) := by
  classical
  obtain ⟨t,h⟩ := select_cut W₁ hq hd hc hi hdec hb hθ he hr
  have wall (s : joint d e W₁) (hs : FreeZero (jointTrace d e W₁ hb) s) :
      Joint.AtWall hb s := ⟨honly s hs,he.trans area.symm⟩
  have ht := wall t h.trace
  let V : joint d e W₁ → ℝ := fun s => if s = t then 0 else 1
  have E : Included (jointTrace d e W₁ hb) (jointTrace d e W₁ hb) V t t := by
    refine ⟨id,fun y hy => ?_,fun s y hy hs => Or.inr ⟨y,hy,hs,rfl⟩⟩
    simp [V,hy]
  have hm (s) (hs : FreeZero (jointTrace d e W₁ hb) s) : V s ≤ V t :=
    le_of_eq (congrArg V ((wall s hs).unique ht))
  let : CompactSpace (joint d e W₁) := isCompact_iff_compactSpace.mp (Joint.compact d e W₁ hb)
  let : Nonempty (joint d e W₁) := ⟨t⟩
  let : SecondCountableTopology X := e.secondCountableTopology
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let : NormalSpace X := by infer_instance
  exact mixed_connected hq hd hc hi hdec hb hθ hH area he E h.trace hm
    (Joint.area d e W₁ hb) (Joint.action d e W₁) (Joint.regular d e W₁) ht.zero ht.conformal
    (Joint.representation d e W₁ hb) (fun P u _ => Joint.envelope W₁ hd hb P u) hr

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
