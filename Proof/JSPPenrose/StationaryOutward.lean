import JSPPenrose.StationaryAreaTest
import JSPPenrose.StationaryFreeBoundary

/-! Use only the outward inequality for the expansion functional to produce the full adjoint test with nonnegative forcing. -/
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

local instance boundaryOutwardMeasurable : MeasurableSpace T := borel T
local instance boundaryOutwardBorel : BorelSpace T := ⟨rfl⟩


structure Outward (Y : EmbeddedSurface X T) (d : SmoothInitialData X)
    (η : (T → ℝ) → ℝ) (a : T → ℝ) (Z : SurfaceVectorField T) : Prop where
  field : FaceTest.Regular Z
  potential : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a
  outward : ∀ f : T → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f → (∀ p, 0 ≤ f p) →
    0 ≤ η (Y.surfaceDriftOperator d a Z f)

lemma FreeBoundary.adjoint (B : FreeBoundary R ν σ m η)
    (O : Outward Y d η a Z) (nn : ∀ z, 0 ≤ R.u z) :
    ∃ b, FaceTest.Tests Y d (R.u ∘ Y.map) a Z b := by
  let u := R.u ∘ Y.map
  have hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u := R.lapse.comp Y.smoothEmbedding.contMDiff
  let b := Y.surfaceDriftOperator d a (-Z) u
  have hv := O.field
  unfold FaceTest.Regular at hv
  have hb := FaceTest.drift_smooth Y d O.potential hv.neg_section hu
  have he (f : T → ℝ) (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) :
      (∫ y, u y * Y.surfaceDriftOperator d a Z f y ∂Y.inducedAreaMeasure d) =
      ∫ y, f y * b y ∂Y.inducedAreaMeasure d :=
    Y.integral_surfaceDriftOperator_adjoint d a Z u f O.potential.continuous hv hu hf
  refine ⟨b,hu,hv,O.potential,hb,fun y => nn _,?_,he⟩
  refine OneSided.nonnegative (Y := Y) (d := d) ?_ hb
  intro f hf hn
  have h := O.outward f hf hn
  rw [B.derivative _ (FaceTest.drift_smooth Y d O.potential hv hf)] at h
  rw [← he f hf]
  simpa only [mul_comm,u,Function.comp_apply] using h

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
