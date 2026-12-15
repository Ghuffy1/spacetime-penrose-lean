import JSPPenrose.BrayNullCommutation
import JSPPenrose.BrayNullSource

/-! The transverse sectional curvature controls twice the tangential derivative. -/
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

open Moments.Parallel
variable [T2Space X]
include H

lemma normal_section (hv : 𝑔 𝑛 v = 0) :
    𝑔 (d.riemannTensor x v 𝑛 𝑛) v =
      - 𝑑𝑘 v 𝑛 v + 𝑑𝑘 𝑛 v v - 𝑘 𝑛 𝑛 * 𝑘 v v + 𝑘 𝑛 v ^ 2 - screen R x v := by
  obtain ⟨V,hV,h₁⟩ := Moments.Parallel.extend d v
  obtain ⟨U,hU,h₂⟩ := Moments.Parallel.extend d 𝑛
  have h := d.riemannTensor_eq (hV.reg x) (hU.reg x) (H.nreg x)
  rw [h₁,h₂,curvatureOnFields,Pi.sub_apply,Pi.sub_apply,covariantDerivative_apply,
    covariantDerivative_apply,covariantDerivative_apply,h₁,h₂,bracket_zero hV hU,
    map_zero,sub_zero] at h
  rw [h,map_sub (𝑔),sub_apply,H.second_derivative hU v hv,H.second_derivative hV 𝑛 hv,
    h₁,h₂,H.unit,H.normal_component,H.acceleration hv,H.derivative_pairing,hv,screen]
  ring

lemma tangential (hv : 𝑔 𝑛 v = 0) :
    2 * screen R x v =
      d.ricciValue x v v - 𝑔 (d.riemannTensor x v 𝑛 𝑛) v +
        (tau d x - 𝑘 𝑛 𝑛) * 𝑘 v v - 𝑘 (shape d x v) v + 𝑘 𝑛 v ^ 2 := by
  linear_combination H.source hv + H.normal_section hv

end NullKilling

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

