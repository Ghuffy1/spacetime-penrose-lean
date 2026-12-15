import JSPPenrose.AreaCoefficients

/-! Exact Jacobian of a simultaneous perturbation on each tangent plane. -/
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

variable {A : Operator X} {L : Operator X} {r : ℝ}
local notation "𝕏" => Y.map p
local notation "𝑔" => d.metric.inner (Y.map p)
local notation "𝑉" => vec Y d p

open Directions.Conformal Mixed
variable {e : AsymptoticEnd X} {P : Feasible.Potential e d} {u : X → ℝ}
    (B : Bulk e d P.forcing) (F : ScalarPart P u)

lemma polynomial_det (h : Polynomial.Fields d A L) (s : ℝ) :
    (planeMetric Y d p (Polynomial.data h s)).det = gram s (coeff Y d p A f) := by
  have he (i j : Fin 2) :
      planeMetric Y d p (Polynomial.data h s) i j =
        (if i = j then (1:ℝ) else 0) + 2*s * 𝑔 (A 𝕏 (𝑉 i)) (𝑉 j) +
        2*s*s * 𝑔 (A 𝕏 (𝑉 i)) (A 𝕏 (𝑉 j)) := by
    change Polynomial.metric d A s _ _ _ = _
    rw [Polynomial.metric_value h.metric_symm,unit]
  rw [Matrix.det_fin_two,he,he,he,he,h.metric_symm _ (𝑉 1) (𝑉 0),
    d.metric.symm _ (A 𝕏 (𝑉 1)) (A 𝕏 (𝑉 0))]
  simp [gram,entry,coeff]

lemma mixed_ratio (s : ℝ) (hs : parameter F.value s = s) :
    ratio Y d p (Mixed.path B F s) = jac s (coeff Y d p B.metric F.value) := by
  have he : planeMetric Y d p (Mixed.path B F s) =
      (1 + s * F.value 𝕏)^4 • planeMetric Y d p (Polynomial.data B.good.toFields s) := by
    ext i j
    change factor F.value s 𝕏 ^ 4 * _ = _
    rw [factor,hs]
    rfl
  have hp : 0 ≤ (1 + s * F.value 𝕏)^4 := by positivity
  rw [ratio,he,Matrix.det_smul,Fintype.card_fin,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp,
    polynomial_det Y d p (f:=F.value)]
  rfl

end Velocity.AreaChange
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
