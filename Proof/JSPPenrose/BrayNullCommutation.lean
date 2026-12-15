import JSPPenrose.BrayNullShift

/-! Differentiate the normalized shift in a frame parallel at the point. -/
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

include H

lemma second_derivative (h : Flat d x V) (u : SpatialTangent x) (hv : 𝑔 𝑛 v = 0) :
    𝑔 (d.connection (d.covariantDerivative V (normal R)) x u) v =
      𝑘 𝑛 (V x) * 𝑔 (𝑩 u) v -
        (𝑔 𝑛 (V x) * 𝑔 (𝑫 u) v + 𝑔 (𝑩 u) (V x) * 𝑔 𝑊 v) -
        𝑑𝑘 u (V x) v := by
  let a := pair d (raised d (normal R)) V
  let c := pair d (normal R) V
  have ha : C∞ a := pair_reg d (raised_regular d H.nreg) h.reg
  have hc : C∞ c := pair_reg d H.nreg h.reg
  have hr : Regular (a • normal R) := fun y => (ha y).smul_section (H.nreg y)
  have hs : Regular (c • drift R) := fun y => (hc y).smul_section (H.wreg y)
  have ht : Regular (a • normal R - c • drift R) := fun y => (hr y).sub_section (hs y)
  have he : d.covariantDerivative V (normal R) =
      a • normal R - c • drift R - raised d V := by
    funext y
    rw [covariantDerivative_apply,H.derivative]
    rw [← shape_pair]
    rfl
  have hd : δ c x u = 𝑔 (𝑩 u) (V x) := by
    rw [show c = pair d (normal R) V from rfl,derivative_pair H.nreg h.reg,h.jet,zero_apply,
      map_zero,add_zero]
  rw [he,d.connection_sub ((ht x).mdifferentiableAt (by simp))
      ((raised_regular d h.reg x).mdifferentiableAt (by simp)),
    d.connection_sub ((hr x).mdifferentiableAt (by simp)) ((hs x).mdifferentiableAt (by simp)),
    sub_apply,sub_apply,product d ha H.nreg,product d hc H.wreg,hd,
    map_sub (𝑔),sub_apply,raised_deriv h.reg,h.jet,zero_apply]
  simp only [a,c,pair,raised,shape_pair,map_sub,sub_apply,map_add,add_apply,map_smul,
    smul_apply,smul_eq_mul,hv,map_zero,zero_apply,mul_zero,add_zero]

end NullKilling

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

