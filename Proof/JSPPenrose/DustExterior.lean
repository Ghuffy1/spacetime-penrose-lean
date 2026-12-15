import JSPPenrose.DustInterior
import JSPPenrose.FeasibleExterior

/-! Rigidity of the selected exterior using a single class of compact interior tests. -/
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
variable [ConnectedSpace X] [NoncompactSpace X] [Nonempty T]

variable {Y₁ : T → BoundaryPoint X} {σ₁ : ConnectedComponents (BoundaryPoint X) → HorizonSign}

open Parallel
theorem tensor_rigidity (hq : ‖q.momentum‖ < q.energy) (hd : e.HasRequiredDecay d)
    (hdec : d.SatisfiesDominantEnergyCondition)
    (area : d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X) = 16 * Real.pi * q.mass ^ 2)
    (B : Faces ν) (A : Feasible.Potential e d)
    (D : Dust.SeamDirections U t ν σ q.mass A.forcing)
    (P : ChargeDirections U t q (restFrame q hq) A.forcing)
    (O : OutwardDirections U t ν q.mass A.forcing a₀ Z₀)
    (E : Included F₀ F V₀ t₀ t) (ht : FreeZero F₀ t₀)
    (hmax : ∀ s, FreeZero F₀ s → V₀ s ≤ V₀ t₀)
    (G : Separation.Area F) (J : Operator X → I → ℝ)
    (H : Dust.InteriorDirections U (2 * kappa q.mass) A.forcing J)
    (hz : ∀ L : Operator X, (∀ p, L (Y.map p) = 0) → J L t = 0)
    (hn : ∀ f : X → ℝ, InteriorTest f → J (Dust.halfMetric d f) = G.normal f)
    (hs : A.StrictIn U)
    (he : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass ^ 2)
    (paths : Feasible.Paths q (restFrame q hq) A.forcing Y₁ σ₁ U)
    (ham : ∀ D : SmoothInitialData X, SmoothWindow.HasOutermost D)
    (hr : HalfInequality.{u}) :
    ∃ Φ, Patch.Realizes d q.mass Φ := by

  exact exterior_rigidity hq hd hdec area B A (D.compact B H hz) P O E ht hmax G
    (Dust.slice hdec G A.forcing_smooth.continuous A.forcing_pos H hn) hs he paths ham hr

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
