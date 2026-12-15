import JSPPenrose.HorizonAdjoint
import JSPPenrose.TwistEquations

/-! A one-sided first variation tested on smooth outward speeds implies the pointwise sign of its density. -/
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

local instance boundaryAreaTestMeasurable : MeasurableSpace T := borel T
local instance boundaryAreaTestBorel : BorelSpace T := ⟨rfl⟩


def OneSided (Y : EmbeddedSurface X T) (d : SmoothInitialData X) (b : T → ℝ) : Prop :=
  ∀ f : T → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f → (∀ p, 0 ≤ f p) →
    0 ≤ ∫ p, f p * b p ∂Y.inducedAreaMeasure d

theorem OneSided.nonnegative {b : T → ℝ}
    (h : OneSided Y d b) (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ b) (p : T) :
    0 ≤ b p := by
  by_contra! hn
  let : Measure.IsOpenPosMeasure (Y.inducedAreaMeasure d) := Y.inducedAreaMeasure_isOpenPosMeasure d
  let f := fun z => expNegInvGlue (-b z)
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f :=
    expNegInvGlue.contDiff.contMDiff.comp hb.neg
  have hc := (hf.continuous.mul hb.continuous).neg
  have hp (z : T) : 0 ≤ -(f z * b z) := by
    rcases le_total (b z) 0 with hz|hz
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (expNegInvGlue.nonneg _) hz)
    simp only [f,expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr hz),zero_mul,neg_zero,le_refl]
  have he : 0 < ∫ z, -(f z * b z) ∂Y.inducedAreaMeasure d :=
    integral_pos_of_integrable_nonneg_ne_zero hc (Y.continuous_integrable_inducedArea d hc) hp
      (neg_ne_zero.mpr (mul_ne_zero (expNegInvGlue.pos_of_pos (neg_pos.mpr hn)).ne' hn.ne))
  rw [integral_neg] at he
  exact he.not_ge (neg_nonpos.mpr (h f hf (fun _ => expNegInvGlue.nonneg _)))

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
