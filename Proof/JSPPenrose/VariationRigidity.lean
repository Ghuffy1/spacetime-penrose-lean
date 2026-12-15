import JSPPenrose.VariationCharge
import JSPPenrose.VariationSpatialMotion

/-! Schwarzschild rigidity from a smooth representative of the selected-cut multiplier, active directions and the physical area and charges. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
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

variable [ConnectedSpace X] [NoncompactSpace X] [Nonempty T]

theorem rigidity (hq : ‖q.momentum‖ < q.energy) (hd : e.HasRequiredDecay d)
    (hdec : d.SatisfiesDominantEnergyCondition)
    (area : d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X) = 16 * Real.pi * q.mass ^ 2)
    (B : Faces ν) (hw : C∞ w)
    (D : CompactDirections U t ν σ q.mass w)
    (P : ChargeDirections U t q (restFrame q hq) w)
    (O : OutwardDirections U t ν q.mass w a₀ Z₀)
    (H : Balance N (2 * kappa q.mass) t) (J : Interior w N.active R) :
    ∃ F, Patch.Realizes d q.mass F := by
  have hm : 0 < q.mass := by
    rw [← (frame_coordinates hq).1]
    exact (restFrame q hq).positive
  obtain ⟨A,K⟩ := D.adjoint B H e hw.continuous hdec J
  have hz := D.zeroLaw B H
  exact charged_rigidity hq hd A (D.free B H A K e)
    (O.outward H e A hw.continuous hz J hm) B.cover (P.endVariations H A hw hz J) area

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
