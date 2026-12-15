import JSPPenrose.FarFieldQuadraticRate

/-! Exact energy polynomial for the momentum variation with uniform remainder estimates. -/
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

def velocity (M Q R : TensorField) (z : E) :=
  (energyPart M Q R z + energyPart M R Q z) / 2

def quadratic (M R : TensorField) (z : E) := energyPart M R R z / 2

lemma energy_formula (M Q R : TensorField) (z : E) (s : ℝ) :
    energyDensity M (Q + s • R) z =
      energyDensity M Q z + s * velocity M Q R z + s^2 * quadratic M R z := by
  unfold energyDensity
  rw [show JSPPenrose.tensorNormSq M (Q + s • R) z = cross M (Q + s • R) (Q + s • R) z from rfl,
    show JSPPenrose.tensorNormSq M Q z = cross M Q Q z from rfl,trace_increment,cross_left,
    cross_right,cross_right]
  unfold velocity quadratic energyPart
  ring

include h in
lemma energy_uniform :
    ∀ᶠ z in 𝓕, ∀ s, (𝑫 s).intrinsicEnergyDensity (e.chart.symm z) =
      d.intrinsicEnergyDensity (e.chart.symm z) + s * velocity 𝒈 𝒌 (shiftTensor 𝒈 p) z +
        s^2 * quadratic 𝒈 (shiftTensor 𝒈 p) z := by
  filter_upwards [tensor_uniform h,far_target e] with z hz ht s
  rw [e.intrinsicEnergyDensity_eq_coordinates _ ht,e.intrinsicEnergyDensity_eq_coordinates _ ht,
    ← energy_formula]
  change energyDensity 𝒈 _ z = _
  simp only [energyDensity,JSPPenrose.tensorNormSq,JSPPenrose.tensorTrace,hz s]

lemma velocity_rate (hd : e.HasRequiredDecay d) (p : E) :
    Rate (7/2) (velocity 𝒈 𝒌 (shiftTensor 𝒈 p)) := by
  have h₁ := (part_rate hd (tensor_rate hd) (shift_rate hd p)).le (t:=7/2) (by norm_num)
  have h₂ := (part_rate hd (shift_rate hd p) (tensor_rate hd)).le (t:=7/2) (by norm_num)
  unfold velocity
  simp only [div_eq_mul_inv]
  exact (h₁.add h₂).times (Rate.constant _) (by ring)

lemma quadratic_rate (hd : e.HasRequiredDecay d) (p : E) :
    Rate 4 (quadratic 𝒈 (shiftTensor 𝒈 p)) := by
  unfold quadratic
  simp only [div_eq_mul_inv]
  exact (part_rate hd (shift_rate hd p) (shift_rate hd p)).times (Rate.constant _) (by norm_num)

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
