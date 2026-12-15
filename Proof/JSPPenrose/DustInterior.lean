import JSPPenrose.DustScaling
import JSPPenrose.DustMetricTest

/-! Recovering the compact adjoint tests from interior variations and two boundary variations. -/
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


open Parallel
namespace Dust
structure SeamDirections (U : Submodule ℝ (Slots d ⊕ T ⊕ I → ℝ)) (t : I)
    (ν : Y.UnitNormalField d) (σ : T → Bool) (m : ℝ) (w : X → ℝ) : Prop where
  locally : ∀ p, ∀ᶠ q in 𝓝 p, σ q = σ p
  conformal : ∀ f : X → ℝ, C∞ f → HasCompactSupport f →
    OnCut U (2 * kappa m) t ((8:ℝ) • confSample d w f) ((4:ℝ) • slope ν f)
      (4 * ∫ p, f (Y.map p) ∂Y.inducedAreaMeasure d) 0
  pure : ∀ f : X → ℝ, C∞ f → HasCompactSupport f →
    OnCut U (2 * kappa m) t ((2:ℝ) • pureSample d w f)
      (fun p => f (Y.map p) * Patch.sign (σ p)) 0 0

omit [CompactSpace T] in
theorem SeamDirections.compact {area : Operator X → I → ℝ}
    (D : SeamDirections U t ν σ m w) (B : Faces ν)
    (H : InteriorDirections U (2 * kappa m) w area)
    (hz : ∀ A : Operator X, (∀ p, A (Y.map p) = 0) → area A t = 0) :
    CompactDirections U t ν σ m w := by
  refine ⟨D.locally,D.conformal,D.pure,?_,?_⟩
  · intro f hf V W h k
    obtain ⟨r,j⟩ := H.direction (stress_test d hf h k) (stress_matches d w hf.1 h k)
    exact ⟨_,r,hz _ (fun _ => rfl),j⟩
  intro f hf V W h k
  obtain ⟨r,j⟩ := H.direction (metric_test d hf h k) (metric_matches d w hf.1 h k)
  apply OnCut.unscale
  refine ⟨_,r,hz _ ?_,j⟩
  intro p
  have hp : Y.map p ∈ (𝓡∂ 3).boundary X := B.cover ▸ mem_range_self p
  rw [← (𝓡∂ 3).compl_interior] at hp
  have hn : Y.map p ∉ tsupport f := fun hx => hp (hf.2.2 hx)
  rw [dyad,(test_vanishes (d:=d) hn).1,zero_smul]

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
