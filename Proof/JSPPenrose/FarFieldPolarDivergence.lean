import JSPPenrose.FarFieldPolar

/-! Euclidean divergence cancellation for the trace-reversed momentum tensor. -/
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

lemma polar_partial (p z : E) (i j k : I₃) :
    partialDerivative i (fun y => polar p y j k) z = matrix p (D F z (ℯ i)) j k := by
  change D (tensorEntryMap j k ∘ polar p) z (ℯ i) = _
  rw [fderiv_comp z (tensorEntryMap j k).differentiableAt
    ((polar_reg p).differentiable (by simp) z),(tensorEntryMap j k).fderiv,polar_deriv]
  rfl

lemma dir (i j : I₃) : ⟪ℯ i,ℯ j⟫ = if i = j then 1 else 0 := by
  rw [basis_inner]
  simp [spatialDirection]

lemma div (hz : 3 < ‖z‖) (p : E) (j : I₃) :
    (∑ i, partialDerivative i (fun y => polar p y i j) z) = 0 := by
  have he (i : I₃) : ⟪D F z (ℯ i),ℯ j⟫ = (D F z (ℯ j)) i := by
    rw [force_symmetric hz,real_inner_comm,basis_inner]
  have hi (i : I₃) : ⟪D F z (ℯ i),ℯ i⟫ = (D F z (ℯ i)) i := by
    rw [real_inner_comm,basis_inner]
  have hk (i : I₃) : ⟪p,ℯ i⟫ = p i := by rw [real_inner_comm,basis_inner]
  simp only [polar_partial,matrix,stress_pair,he,hi,hk,dir,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul,force_div hz,zero_mul,add_zero,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← dot_components,real_inner_comm,sub_self]

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
