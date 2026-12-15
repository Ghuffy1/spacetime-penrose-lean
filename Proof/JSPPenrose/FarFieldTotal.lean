import JSPPenrose.FarFieldStrict

/-! A common integrable majorant for both constraints along the affine stress path. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
local notation "𝓕" => cocompact SpatialPoint
variable {x y z p v : E} {L t r c : ℝ}


namespace FarField
open Asymptotics EndJet
open scoped Matrix.Norms.Elementwise
variable {u w : E} {i j k : SpatialIndex}
local notation "F" => Mean.force 1
local notation "I₃" => SpatialIndex
local notation "ℯ" => spatialDirection

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {f g : X → ℝ}
open AsymptoticEnd SmoothInitialData
local notation "𝒈" => e.metricInCoordinates d
local notation "𝒌" => e.tensorInCoordinates d
local notation "𝐶" => e.toSmoothCoordinateChart

variable {Z : Dyads X} (h : Dyads.Matches e d Z p)
local notation "𝑫" => Z.family d

open Moments.Feasible
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "χ" => e.chart.symm
local notation "μ" => SmoothInitialData.intrinsicEnergyDensity
local notation "ν" => SmoothInitialData.intrinsicMomentumNormSq
variable {a : ℝ}

variable (A : Potential e d) (hg : Scalar e g coulomb)

local notation "J" => SmoothInitialData.intrinsicMomentumNorm

def total (d : SmoothInitialData X) (y : X) := ‖μ d y‖ + J d y

lemma total_nonneg (d : SmoothInitialData X) (y : X) : 0 ≤ total d y :=
  add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

lemma total_cont (d : SmoothInitialData X) : Continuous (total d) :=
  d.intrinsicEnergyDensity_smooth.continuous.norm.add d.intrinsicMomentumNorm_continuous

include h in
lemma total_shift (hd : e.HasRequiredDecay d) (A : Weight e d) :
    ∀ᶠ z in 𝓕, ∀ s, 0 ≤ s → s ≤ 1 →
      total (𝑫 s) (χ z) ≤ total d (χ z) + 3 * A.forcing (χ z) := by
  filter_upwards [energy_uniform h,momentum_bound h,(velocity_rate hd p).control A one_pos,
    ((quadratic_rate hd p).le (t:=7/2) (by norm_num)).control A one_pos,
    (increment_rate h hd).control A one_pos] with z he hm hu hv hj s hs hs'
  simp only [one_mul] at hu hv hj
  have mul_bound {u t : ℝ} (hu : ‖u‖ ≤ A.forcing (χ z)) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      ‖t*u‖ ≤ A.forcing (χ z) := by
    rw [norm_mul,Real.norm_of_nonneg ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans hu
  unfold total intrinsicMomentumNorm
  rw [he s]
  have hz := norm_add_le (μ d (χ z)) (s*velocity 𝒈 𝒌 (shiftTensor 𝒈 p) z)
  have hz' := norm_add_le (μ d (χ z) + s*velocity 𝒈 𝒌 (shiftTensor 𝒈 p) z)
    (s^2*quadratic 𝒈 (shiftTensor 𝒈 p) z)
  linarith only [hz,hz',hm s hs,mul_bound hu hs hs',mul_bound hv (sq_nonneg s) (by nlinarith),
    (Real.le_norm_self _).trans (mul_bound hj hs hs')]

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
