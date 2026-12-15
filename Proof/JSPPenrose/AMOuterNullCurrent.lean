import JSPPenrose.TwistOriginalTails

/-! A nonsingular current adapted to the null end and its two product identities. -/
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

namespace Null

def combined (R : Potentials d) := current R + R.N • electric R

def weighted (R : Potentials d) := (fun x => (R.N x + 1)⁻¹) • combined R

lemma combined_reg (R : Potentials d) : Regular (combined R) :=
  fun x => (current_reg R x).add_section ((R.regular x).smul_section (electric_reg R x))

variable (H : Equations R)
include H

lemma pos (x : X) : 0 < R.N x + 1 := add_pos_of_nonneg_of_pos (H.active x).2.1 one_pos

lemma weighted_reg : Regular (weighted R) :=
  fun x => (((R.regular x).add contMDiffAt_const).inv₀ (pos H x).ne').smul_section (combined_reg R x)

lemma combined_divergence (x : X) :
    R.u x * d.vectorDivergence (combined R) x = square R x +
      2 * R.N x * d.metric.inner x (electric R x) (electric R x) + 2 * (aligned R x)^2 := by
  have he := electric_reg R x
  have hn := R.regular x
  rw [combined,d.vectorDivergence_add ((current_reg R x).mdifferentiableAt (by simp))
      ((hn.smul_section he).mdifferentiableAt (by simp)),
    d.vectorDivergence_smul (hn.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp)),
    H.balance,mul_zero,zero_add,mul_add,H.moment,square,aligned,
    d.metric.symm x (R.Y x) (electric R x),current,flux_value]
  ring

lemma combined_derivative (x : X) :
    R.u x * ∂₃ R.N x (combined R x) =
      2 * (R.N x)^2 * d.metric.inner x (electric R x) (electric R x) +
      2 * R.N x * (aligned R x)^2 - 2 * d.metric.inner x (current R x) (current R x) := by
  change R.u x * ∂₃ R.N x (current R x + R.N x • electric R x) = _
  rw [map_add,map_smul,smul_eq_mul,mul_add,mul_left_comm (R.u x),H.moment,H.moment,
    d.metric.symm x (R.Y x) (current R x),H.orthogonal,d.metric.symm x (R.Y x) (electric R x),
    d.metric.symm x (electric R x) (current R x),aligned]
  ring

lemma combined_product : (R.N + fun _ => 1) • weighted R = combined R := by
  funext y
  change (R.N y+1) • ((R.N y+1)⁻¹ • combined R y) = _
  exact smul_inv_smul₀ (pos H y).ne' _

end Null

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
