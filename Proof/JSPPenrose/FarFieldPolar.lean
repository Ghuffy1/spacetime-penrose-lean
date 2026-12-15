import JSPPenrose.FarFieldForceDecay

/-! The asymptotic momentum tensor as a linear image of the inverse-square force. -/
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

def matrix (p b : E) : CovariantTensor := fun i j => ⟪stress p b (ℯ i),ℯ j⟫

def bank (p : E) : E →L[ℝ] CovariantTensor :=
  LinearMap.toContinuousLinearMap
    { toFun := matrix p
      map_add' := by
        intro b c
        ext i j
        simp only [matrix,stress_pair,Matrix.add_apply,inner_add_left]
        ring
      map_smul' := by
        intro a b
        ext i j
        simp only [matrix,stress_pair,Matrix.smul_apply,real_inner_smul_left,RingHom.id_apply,
          smul_eq_mul]
        ring }

def polar (p : E) : TensorField := bank p ∘ F

lemma polar_value (p z : E) (i j : I₃) :
    polar p z i j = ⟪stress p (F z) (ℯ i),ℯ j⟫ := rfl

lemma polar_reg (p : E) : ContDiff ℝ ∞ (polar p) :=
  (bank p).contDiff.comp (Mean.force_smooth 1)

lemma polar_deriv (p z : E) : D (polar p) z = (bank p).comp (D F z) := by
  rw [polar,fderiv_comp z (bank p).differentiableAt
    ((Mean.force_smooth 1).differentiable (by simp) z),(bank p).fderiv]

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
