import JSPPenrose.AreaTangentTrace
import JSPPenrose.AreaMeasureRatio

/-! A uniform pointwise estimate integrates against the fixed induced measure. -/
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

namespace Velocity.AreaChange
open Parallel ContinuousLinearMap
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 130000
variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S]
    [IsManifold (𝓡 2) ∞ S] (Y : EmbeddedSurface X S)
    (d D : SmoothInitialData X) (p : S)
local notation "𝕀" => Fin 2
local notation "𝓣" => trivializationAt SurfacePoint (SurfaceTangent : S → Type _)
local notation "𝑒" => EuclideanSpace.basisFun (Fin 2) ℝ

variable [CompactSpace S]
open EmbeddedSurface

lemma finite : IsFiniteMeasure (Y.inducedAreaMeasure d) :=
  ⟨(Y.area_eq_induced d) ▸ Y.area_lt_top d⟩

lemma area_ratio : Y.realArea D = ∫ z, ratio Y d z D ∂Y.inducedAreaMeasure d := by
  rw [realArea,Y.area_eq_induced,measure Y d D,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ,integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z => ratio_nonneg Y d D z)
      (continuous_ratio Y d D).aestronglyMeasurable]

lemma area_one : Y.realArea d = ∫ _z, (1:ℝ) ∂Y.inducedAreaMeasure d := by
  rw [area_ratio Y d d]
  simp only [ratio,identity,Matrix.det_one,Real.sqrt_one]

def first (A : Operator X) := ∫ z, tangent Y d z A ∂Y.inducedAreaMeasure d

lemma integrable {A : Operator X} (ha : SmoothOp A) (hs : Dust.Symmetric d A) :
    Integrable (fun z => tangent Y d z A) (Y.inducedAreaMeasure d) := by
  let : IsFiniteMeasure (Y.inducedAreaMeasure d) := finite Y d
  exact (tangent_cont Y d ha hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma lower {A : Operator X} (ha : SmoothOp A) (hs : Dust.Symmetric d A)
    (s ε : ℝ) (h : ∀ z, 1 + s * (tangent Y d z A - ε) ≤ ratio Y d z D) :
    Y.realArea d + s * (first Y d A - ε * Y.realArea d) ≤ Y.realArea D := by
  let : IsFiniteMeasure (Y.inducedAreaMeasure d) := finite Y d
  have ht := integrable Y d ha hs
  have h₀ := ht.sub (integrable_const ε)
  have h₁ := (integrable_const (1:ℝ)).add (h₀.const_mul s)
  have h₂ : Integrable (fun z => ratio Y d z D) (Y.inducedAreaMeasure d) :=
    (continuous_ratio Y d D).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hu := integral_mono h₁ h₂ h
  rw [integral_add' (integrable_const (1:ℝ)) (h₀.const_mul s),integral_const_mul,
    integral_sub' ht (integrable_const ε),← area_one Y d,← area_ratio Y d D] at hu
  have hε : (∫ _z, ε ∂Y.inducedAreaMeasure d) = ε * Y.realArea d := by
    rw [area_one,integral_const,integral_const,smul_eq_mul,smul_eq_mul]
    ring
  rw [hε] at hu
  exact hu

end Velocity.AreaChange
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
