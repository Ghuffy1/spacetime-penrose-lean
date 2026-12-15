import JSPPenrose.VariationRigidity

/-! Use of the second separation on the exterior of a maximal free-zero cut. -/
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

open Separation.Area
variable {X₀ I₀ : Type*} [TopologicalSpace X₀]
  [ChartedSpace (EuclideanHalfSpace 3) X₀] [IsManifold (𝓡∂ 3) ∞ X₀]
  [TopologicalSpace I₀] [CompactSpace I]
  {F₀ : Separation.TraceFamily X₀ I₀} {F : Separation.TraceFamily X I} {V₀ : I₀ → ℝ} {t₀ : I₀}

omit [TopologicalSpace T] [T2Space T] [CompactSpace T] [ChartedSpace SurfacePoint T]
    [IsManifold (𝓡 2) ∞ T] in
theorem selected_balance {c : ℝ} (E : Included F₀ F V₀ t₀ t) (ht : FreeZero F₀ t₀)
    (hmax : ∀ s, FreeZero F₀ s → V₀ s ≤ V₀ t₀)
    (G : Separation.Area F) (h : G.SliceTests U c) (hc : 0 < c) (N : Multipliers U) :
    Balance N c t := by
  intro a b s q D
  obtain ⟨k,hk,rfl,hd⟩ := D
  exact G.second E ht hmax h hc N hk hd

variable [ConnectedSpace X] [NoncompactSpace X] [Nonempty T]

theorem selected_rigidity (hq : ‖q.momentum‖ < q.energy) (hd : e.HasRequiredDecay d)
    (hdec : d.SatisfiesDominantEnergyCondition)
    (area : d.surfaceAreaMeasure.real ((𝓡∂ 3).boundary X) = 16 * Real.pi * q.mass ^ 2)
    (B : Faces ν) (hw : C∞ w)
    (D : CompactDirections U t ν σ q.mass w)
    (P : ChargeDirections U t q (restFrame q hq) w)
    (O : OutwardDirections U t ν q.mass w a₀ Z₀)
    (E : Included F₀ F V₀ t₀ t) (ht : FreeZero F₀ t₀)
    (hmax : ∀ s, FreeZero F₀ s → V₀ s ≤ V₀ t₀)
    (G : Separation.Area F) (h : G.SliceTests U (2 * kappa q.mass))
    (hs : Strong U) (hf : Forbidden U)
    (hreg : ∀ N : Multipliers U, Balance N (2 * kappa q.mass) t →
      ∃ R : Potentials d, Interior w N.active R) :
    ∃ Φ, Patch.Realizes d q.mass Φ := by
  have hm : 0 < q.mass := by
    rw [← (frame_coordinates hq).1]
    exact (restFrame q hq).positive
  have hc : 0 < 2 * kappa q.mass := by rw [kappa];positivity
  let : Nonempty I := ⟨t⟩
  obtain ⟨N⟩ := multiplier hs hf
  have H := selected_balance E ht hmax G h hc N
  obtain ⟨R,J⟩ := hreg N H
  exact rigidity hq hd hdec area B hw D P O H J

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
