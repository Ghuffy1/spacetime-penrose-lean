import JSPPenrose.MixedCharge
import JSPPenrose.MixedTrials
import JSPPenrose.MixedStrict
import JSPPenrose.MixedInterior

/-! Selection of a maximal good cut before restriction to its exterior. -/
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
theorem maximal_zero [Nonempty I] (hq : ‖q.momentum‖ < q.energy)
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
    (hen : ∀ (P : Feasible.Potential e d) (u : X → ℝ),
      Scalar e u coulomb → AreaEnvelope P u J₀)
    (ham : ∀ D : SmoothInitialData X, SmoothWindow.HasOutermost D)
    (hr : HalfInequality.{u}) :
    ∃ t, FreeZero F t ∧ ∀ y, FreeZero F y → V y ≤ V t := by
  let : CompactSpace (BoundaryPoint X) := isCompact_iff_compactSpace.mp d.compact_boundary
  have hcore := hb.mono e.boundary_subset
  obtain ⟨P⟩ := Feasible.potential hd hcore
  obtain ⟨u,hu⟩ := existsCoulomb hd
  let β := restFrame q hq
  have hv₀ := trials σ₁ β J₀ hc hd hi hcore hq hdec hθ hu (hen P u hu)
  have hd₀ := Velocity.Mixed.interior σ₁ β J₀ q.mass P u hd hdec hJ
  have hk := Velocity.Mixed.strict σ₁ β J₀ q.mass P u hd hcore hJ
  have hpos : 0 < q.mass := by
    rw [← (frame_coordinates hq).1]
    exact (restFrame q hq).positive
  have hslice := Dust.slice hdec G P.forcing_smooth.continuous P.forcing_pos hd₀ hn
  exact G.maximal hslice (by rw [kappa]; positivity) (P.strong hd hcore hk)
    (hv₀.forbidden hq he P.forcing_pos hdec hb ham hr) hv

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
