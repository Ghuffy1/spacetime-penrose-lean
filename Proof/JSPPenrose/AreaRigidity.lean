import JSPPenrose.HalfRigidity
import JSPPenrose.AreaEnvelope

/-! Selection and rigidity using only area integrals in the fixed metric. -/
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

theorem maximal_cut [Nonempty I] (hq : ‖q.momentum‖ < q.energy)
    (hd : e.HasRequiredDecay d) (hc : d.IsComplete) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition)
    (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (hθ : ∀ p : BoundaryPoint X,
      d.boundaryUnitNormal.nullExpansion (σ₁ (ConnectedComponents.mk p)) p = 0)
    (he : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass ^ 2)
    {V : I → ℝ} (hv : Continuous V)
    (G : Separation.Area F) (J₀ : Operator X →ₗ[ℝ] I → ℝ)
    (hJ : RegularArea J₀)
    (hn : ∀ f : X → ℝ, InteriorTest f → J₀ (Dust.halfMetric d f) = G.normal f)
    (hl : Velocity.AreaChange.FirstLimits d J₀)
    (hr : HalfInequality.{u}) :
    ∃ t, FreeZero F t ∧ ∀ y, FreeZero F y → V y ≤ V t := by
  exact maximal_from_half hq hd hc hi hdec hb hθ he hv G J₀ hJ hn
    (fun P u h => Velocity.AreaChange.envelope d hd (hb.mono e.boundary_subset) P u h hJ hl) hr

theorem cut_rigidity (hq : ‖q.momentum‖ < q.energy)
    (hd : e.HasRequiredDecay d) (hc : d.IsComplete) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition)
    (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (hθ : ∀ p : BoundaryPoint X,
      d.boundaryUnitNormal.nullExpansion (σ₁ (ConnectedComponents.mk p)) p = 0)
    (hH : ∀ p, 0 ≤ d.boundaryUnitNormal.meanCurvature p)
    (area : d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X) = 16 * Real.pi * q.mass ^ 2)
    (he : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass ^ 2)
    (E : Included F₀ F V₀ t₀ t) (ht : FreeZero F₀ t₀)
    (hmax : ∀ s, FreeZero F₀ s → V₀ s ≤ V₀ t₀)
    (G : Separation.Area F) (J₀ : Operator X →ₗ[ℝ] I → ℝ)
    (hJ : RegularArea J₀) (hZ : ZeroOnSeam t J₀) (hT : AtSeam d t J₀)
    (hn : ∀ f : X → ℝ, InteriorTest f → J₀ (Dust.halfMetric d f) = G.normal f)
    (hl : Velocity.AreaChange.FirstLimits d J₀)
    (hr : HalfInequality.{u}) :
    ∃ Φ, Patch.Realizes d q.mass Φ := by
  let : Nonempty I := ⟨t⟩
  exact mixed_from_half hq hd hc hi hdec hb hθ hH area he E ht hmax G J₀ hJ hZ hT hn
    (fun P u h => Velocity.AreaChange.envelope d hd (hb.mono e.boundary_subset) P u h hJ hl) hr

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
