import JSPPenrose.BrayNullShift

/-! The tangential component of the stationary second equation, with no
assumption of vanishing matter. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace NullKilling
variable (H : NullKilling R)
local notation "𝑢" => R.u x
local notation "𝑌" => R.Y x
local notation "𝑔" => d.metric.inner x
local notation "𝑘" => d.secondFundamentalForm x
local notation "𝑛" => normal R x
local notation "𝑊" => drift R x
local notation "𝑑𝑘" => d.secondFundamentalDerivative x
local notation "𝑩" => d.connection (normal R) x
local notation "𝑫" => d.connection (drift R) x
variable {v b : SpatialTangent x}

def screen (R : Potentials d) (x : X) (v : SpatialTangent x) :=
  d.metric.inner x (d.connection (drift R) x v) v +
    d.metric.inner x (drift R x) v ^ 2

include H

lemma source (hv : 𝑔 𝑛 v = 0) :
    screen R x v = d.ricciValue x v v + tau d x * 𝑘 v v -
      𝑘 (shape d x v) v + 𝑑𝑘 v 𝑛 v - 𝑑𝑘 𝑛 v v := by
  have h₁ := H.equations.second x v v
  have h₂ := electric_deriv R v v
  rw [d.tensor_symmetric x v (d.connection R.Y x v)] at h₁
  rw [H.electric_rate] at h₂
  rw [H.shift,H.shift_deriv,hv,d.secondFundamentalDerivative_smul_direction] at h₁
  rw [H.shift,H.shift_deriv,hv] at h₂
  simp only [map_smul,smul_apply,smul_eq_mul,map_sub,sub_apply,hv,zero_smul,sub_zero] at h₁ h₂
  rw [screen]
  apply mul_left_cancel₀ (H.positive x).ne'
  linear_combination h₁ + h₂

end NullKilling

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

