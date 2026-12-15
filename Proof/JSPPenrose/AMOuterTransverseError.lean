import JSPPenrose.AMOuterTransverseTensor
import JSPPenrose.AMOuterTransverseRates

/-! Quadratic connection error and an initial rate for all Codazzi components. -/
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

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 105000



local notation "ι₃" => (𝓡∂ 3)
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "∂₃" => mvfderiv (I:=𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
variable {e : AsymptoticEnd X} {L : ℝ} {y : E} {p : X}
    {ℓ : Λ} {u : ℝ} {v : E}

namespace Transverse

open scoped Develop.Instances RealInnerProductSpace Matrix.Norms.Elementwise
open Develop Asymptotics
local notation "𝓕" => cocompact SpatialPoint
local notation "B" => Develop.Form SpatialPoint
local notation "D" => fderiv ℝ
local notation "C" => e.toSmoothCoordinateChart
variable {ρ : ℝ} {w a b t : E}

open EndJet
variable (hd : e.HasRequiredDecay d) (hk : TensorDecay 1 (ρ+1) (e.tensorInCoordinates d))
include hd hk

lemma mixed_rate (a b t : E) :
    (fun y => tensorForm C d y b (coeff C d a t y)) =O[𝓕] powerOf (5/2 + ρ) := by
  have h := big_little (fixed_big (tensor_rate hk).1 b) (coeff_rate hd a t)
  apply h.isBigO.congr' EventuallyEq.rfl
  filter_upwards [low_power,
    product (show (ρ+1) + (1+1/2) = 5/2 + ρ by ring)] with y hy hp
  rw [hy.2]
  exact hp

lemma error_rate (a b t : E) : error C d a b t =O[𝓕] powerOf (5/2 + ρ) :=
  (mixed_rate hd hk a b t).sub (mixed_rate hd hk b a t)

lemma codazzi_rate (a b t : E) : codazzi C d a b t =O[𝓕] powerOf (ρ+2) := by
  have ht (a b : E) := fixed_big (fixed_big (fixed_big (tensor_rate hk).2 a) b) t
  have hc : curl C d a b t =O[𝓕] powerOf (ρ+2) := (ht a b).sub (ht b a)
  have he := (error_rate hd hk a b t).trans (weaken (show ρ+2 ≤ 5/2 + ρ by linarith))
  apply (hc.sub he).congr' _ EventuallyEq.rfl
  filter_upwards [far_target e] with y hy
  rw [curl_eq C d hy,add_sub_cancel_right]

end Transverse

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
