import JSPPenrose.StationaryBoundaryPair
import JSPPenrose.HorizonAdjoint

/-! Free scalar variations of the normal derivative, conformal value and tangential trace determine the signed horizon laws. The expansion functional uses half the multiplier. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

open EmbeddedSurface
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
  {Y : EmbeddedSurface X T} {p : T}
  {n : ∀ p, SpatialTangent (Y.map p)} {σ : T → Bool} {m : ℝ}
  {f : X → ℝ}

open SchwarzschildGraph

variable {ν : Y.UnitNormalField d} {a : T → ℝ} {Z : SurfaceVectorField T}
    {η : (T → ℝ) → ℝ}


variable [T2Space X] [T2Space T] [CompactSpace T]

local instance boundaryMeasurable : MeasurableSpace T := borel T
local instance boundaryBorel : BorelSpace T := ⟨rfl⟩


structure FreeBoundary (R : Potentials d) (ν : Y.UnitNormalField d) (σ : T → Bool)
    (m : ℝ) (η : (T → ℝ) → ℝ) : Prop where
  locally : ∀ p, ∀ᶠ q in 𝓝 p, σ q = σ p
  momentum : ∀ f : T → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
    (∫ p, f p * normalValue ν R.Y p ∂Y.inducedAreaMeasure d) =
      η (fun p => f p * Patch.sign (σ p))
  derivative : ∀ f : T → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
    η f = ∫ p, f p * R.u (Y.map p) ∂Y.inducedAreaMeasure d
  value : ∀ f : T → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f →
    (∫ p, f p * normalValue ν (electric R) p ∂Y.inducedAreaMeasure d) =
      ∫ p, f p * kappa m ∂Y.inducedAreaMeasure d

namespace FreeBoundary
variable (B : FreeBoundary R ν σ m η)
include B

lemma normal : normalValue ν R.Y = fun p => Patch.sign (σ p) * R.u (Y.map p) := by
  have he := sign_regular B.locally
  apply FaceTest.weak_unique Y d (normal_regular ν R.shift)
    (he.mul (R.lapse.comp Y.smoothEmbedding.contMDiff))
  intro f hf
  rw [B.momentum f hf,B.derivative (fun p => f p * Patch.sign (σ p)) (hf.mul he)]
  simp only [Pi.mul_apply,Function.comp_apply,mul_assoc]

lemma gravity (p : T) : R.force (Y.map p) (ν.value p) = kappa m := by
  have he : normalValue ν (electric R) = fun _ => kappa m :=
    FaceTest.weak_unique Y d (normal_regular ν (electric_reg R)) contMDiff_const B.value
  rw [← electric_pair]
  exact congrFun he p

theorem laws (h : ∀ x, 0 ≤ R.N x) : Patch.SignedSurface Y R ν.value σ m where
  normal := ν.isUnitNormal
  locally := B.locally
  shift p := causal_equality (ν := ν) (σ := σ) (h _) (congrFun B.normal p)
  gravity := B.gravity

end FreeBoundary
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
