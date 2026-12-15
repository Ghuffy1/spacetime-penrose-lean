import JSPPenrose.FarFieldNormRate

/-! Bilinear expansion of the non-curvature part of the energy constraint. -/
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

variable {M Q R : TensorField}

def cross (M Q R : TensorField) (z : E) : ℝ :=
  ∑ a, ∑ b, ∑ c, ∑ j, (M z)⁻¹ a c * (M z)⁻¹ b j * Q z a b * R z c j

def energyPart (M Q R : TensorField) (z : E) : ℝ :=
  JSPPenrose.tensorTrace M Q z * JSPPenrose.tensorTrace M R z - cross M Q R z

lemma cross_left (M Q R U : TensorField) (z : E) (s : ℝ) :
    cross M (Q + s • R) U z = cross M Q U z + s * cross M R U z := by
  simp only [cross,Pi.add_apply,Pi.smul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma cross_right (M Q R U : TensorField) (z : E) (s : ℝ) :
    cross M Q (R + s • U) z = cross M Q R z + s * cross M Q U z := by
  simp only [cross,Pi.add_apply,Pi.smul_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma trace_increment (M Q R : TensorField) (z : E) (s : ℝ) :
    JSPPenrose.tensorTrace M (Q + s • R) z =
      JSPPenrose.tensorTrace M Q z + s * JSPPenrose.tensorTrace M R z := by
  simp only [JSPPenrose.tensorTrace,Pi.add_apply,Pi.smul_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
