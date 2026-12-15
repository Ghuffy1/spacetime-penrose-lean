import JSPPenrose.BrayNullNormalize

/-! Derivatives of the null direction and the electric field after factoring out the lapse. -/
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

include H

lemma rotate (v : SpatialTangent x) :
    rotation R x v = 𝑢 • (𝑔 𝑊 v • 𝑛 - 𝑔 𝑛 v • 𝑊) := by
  have hh := H.vanishes x v
  unfold q at hh
  rw [H.field,H.shift,map_smul (𝑔),smul_apply,smul_eq_mul,
    map_smul (𝑔),smul_apply,smul_eq_mul,sub_eq_zero] at hh
  apply smul_right_injective (SpatialTangent x) (H.positive x).ne'
  dsimp only
  rw [← hh]
  module

lemma shift_deriv (v : SpatialTangent x) :
    d.connection R.Y x v = 𝑢 • (𝑔 𝑊 v • 𝑛 - 𝑔 𝑛 v • 𝑊 - shape d x v) := by
  have h := H.rotate v
  rw [rotation,add_apply,smul_apply] at h
  rw [smul_sub,← h,add_sub_cancel_right]

lemma derivative (v : SpatialTangent x) :
    𝑩 v = 𝑘 𝑛 v • 𝑛 - 𝑔 𝑛 v • 𝑊 - shape d x v := by
  have h := H.shift_deriv v
  rw [show R.Y = R.u • normal R from funext H.shift,
    Moments.Parallel.product d R.lapse H.nreg,H.lapse] at h
  apply smul_right_injective (SpatialTangent x) (H.positive x).ne'
  dsimp only
  rw [eq_sub_of_add_eq h]
  module

lemma derivative_pairing (v w : SpatialTangent x) :
    𝑔 (𝑩 v) w = 𝑘 𝑛 v * 𝑔 𝑛 w - 𝑔 𝑛 v * 𝑔 𝑊 w - 𝑘 v w := by
  simp only [H.derivative,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,shape_pair]

lemma normal_component (v : SpatialTangent x) : 𝑔 (𝑩 v) 𝑛 = 0 := by
  rw [H.derivative_pairing,H.unit,H.transverse,d.tensor_symmetric x v]
  ring

lemma acceleration (hv : 𝑔 𝑛 v = 0) :
    𝑔 (𝑩 𝑛) v = -𝑔 𝑊 v - 𝑘 𝑛 v := by
  rw [H.derivative_pairing,hv,H.unit]
  ring

lemma electric_rate (v w : SpatialTangent x) :
    𝑔 (d.connection (electric R) x v) w =
      𝑢 * (𝑔 (𝑫 v) w + (𝑔 𝑊 v - 𝑘 𝑛 v) * 𝑔 𝑊 w) := by
  rw [show electric R = R.u • drift R from funext H.field,
    Moments.Parallel.product d R.lapse H.wreg,H.lapse]
  simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul]
  ring

end NullKilling

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

