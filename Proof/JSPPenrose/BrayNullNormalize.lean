import JSPPenrose.TwistBalance
import JSPPenrose.TwistElectricDerivative
import JSPPenrose.TwistEnergy
import JSPPenrose.ParallelSkew

/-! The normalized shift and the normalized electric field at identically
null Killing norm. -/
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

structure NullKilling (R : Potentials d) : Prop where
  equations : Equations R
  vanishes : ∀ x, Vanishes R x
  null : ∀ x, R.N x = 0
  positive : ∀ x, 0 < R.u x

def normal (R : Potentials d) : SpatialVectorField X := R.u⁻¹ • R.Y
def drift (R : Potentials d) : SpatialVectorField X := R.u⁻¹ • electric R
def strength (R : Potentials d) : X → ℝ := pair d (drift R) (drift R)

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

lemma inverse : C∞ (R.u⁻¹) :=
  fun y => (R.lapse y).inv₀ (H.positive y).ne'

lemma nreg : Regular (normal R) := fun y => (H.inverse y).smul_section (R.shift y)

lemma wreg : Regular (drift R) := fun y => (H.inverse y).smul_section (electric_reg R y)

lemma smooth : C∞ (strength R) := pair_reg d H.wreg H.wreg

lemma shift (x : X) : R.Y x = R.u x • normal R x :=
  (smul_inv_smul₀ (H.positive x).ne' _).symm

lemma field (x : X) : electric R x = R.u x • drift R x :=
  (smul_inv_smul₀ (H.positive x).ne' _).symm

lemma unit (x : X) : d.metric.inner x (normal R x) (normal R x) = 1 := by
  have h := H.null x
  rw [Potentials.N,H.shift] at h
  simp only [map_smul,smul_apply,smul_eq_mul] at h
  apply mul_left_cancel₀ (sq_pos_of_pos (H.positive x)).ne'
  linarith only [h]

lemma transverse (x : X) : d.metric.inner x (drift R x) (normal R x) = 0 := by
  have h := H.equations.derivative_shift x
  rw [show R.N = fun _ => 0 from funext H.null,mvfderiv_const,zero_apply,H.field,H.shift] at h
  simp only [map_smul,smul_apply,smul_eq_mul] at h
  apply mul_left_cancel₀ (show 2 * R.u x ^ 3 ≠ 0 by have := H.positive x; positivity)
  linarith only [h]

lemma lapse (v : SpatialTangent x) :
    δ R.u x v = 𝑢 * (𝑔 𝑊 v - 𝑘 𝑛 v) := by
  have h := electric_pair R v
  rw [Potentials.force,H.shift,H.field] at h
  simp only [map_smul,smul_apply,smul_eq_mul] at h
  linarith only [h]

end NullKilling

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

