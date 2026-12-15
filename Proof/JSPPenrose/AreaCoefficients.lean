import JSPPenrose.AreaBound
import JSPPenrose.AreaUniform
import JSPPenrose.AreaCoordinates

/-! An orthonormal tangent trace and seven uniformly controlled coefficients. -/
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

def coeff (A : Operator X) (f : X → ℝ) : Coeff :=
  ![𝑔 (A 𝕏 (𝑉 0)) (𝑉 0), 𝑔 (A 𝕏 (𝑉 1)) (𝑉 1), 𝑔 (A 𝕏 (𝑉 0)) (𝑉 1),
    𝑔 (A 𝕏 (𝑉 0)) (A 𝕏 (𝑉 0)), 𝑔 (A 𝕏 (𝑉 1)) (A 𝕏 (𝑉 1)),
    𝑔 (A 𝕏 (𝑉 0)) (A 𝕏 (𝑉 1)), f 𝕏]

def tangent (A : Operator X) := 𝑔 (A 𝕏 (𝑉 0)) (𝑉 0) + 𝑔 (A 𝕏 (𝑉 1)) (𝑉 1)

lemma diag (i : Fin 2) : 𝑔 (𝑉 i) (𝑉 i) = 1 := by rw [unit,if_pos rfl]

lemma rate_eq (A : Operator X) (f : X → ℝ) :
    rate (coeff Y d p A f) = tangent Y d p (A + Directions.Conformal.metric f) := by
  change tangent Y d p A + 4 * f 𝕏 = _
  simp only [tangent,Pi.add_apply,add_apply,Directions.Conformal.metric_apply,
    map_add,map_smul,smul_apply,smul_eq_mul,diag]
  ring

lemma coeff_bound (h : Dust.Symmetric d A) (h₁ : 1 ≤ r)
    (ht : Dust.trace (Polynomial.product A) 𝕏 ≤ r) (hf : |f 𝕏| ≤ r) :
    ∀ i, |coeff Y d p A f i| ≤ r := by
  have ha (i : Fin 2) := (square_bound h (diag Y d p i)).trans ht
  have hu (i : Fin 2) := (diag Y d p i).le.trans h₁
  intro i
  fin_cases i
  · exact pair_bound (ha 0) (hu 0)
  · exact pair_bound (ha 1) (hu 1)
  · exact pair_bound (ha 0) (hu 1)
  · exact pair_bound (ha 0) (ha 0)
  · exact pair_bound (ha 1) (ha 1)
  · exact pair_bound (ha 0) (ha 1)
  exact hf

end Velocity.AreaChange
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
