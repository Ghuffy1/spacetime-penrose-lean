import JSPPenrose.FarFieldHarmonic

/-! The physical Laplacian of the Coulomb direction decays at rate seven halves. -/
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

def correction (M : TensorField) (z : E) (i j : I₃) :=
  ((M z)⁻¹ - 1) i j * partialDerivative i (partialDerivative j coulomb) z -
    (M z)⁻¹ i j * ∑ k, coordinateChristoffel M z k i j * partialDerivative k coulomb z

lemma laplace_eq (M : TensorField) (hz : 3 < ‖z‖) :
    coordinateLaplacian M coulomb z = ∑ i, ∑ j, correction M z i j := by
  rw [coordinateLaplacian,JSPPenrose.tensorTrace]
  conv_rhs => rw [← zero_add (∑ i, ∑ j, correction M z i j),← coulomb_harmonic hz,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have he : partialDerivative a (partialDerivative a coulomb) z =
      ∑ b, (1:CovariantTensor) a b * partialDerivative a (partialDerivative b coulomb) z := by
    simp [Matrix.one_apply]
  conv_rhs => lhs;rw [he]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  simp only [coordinateHessian,correction,Matrix.sub_apply]
  ring

lemma laplace_rate (hd : e.HasRequiredDecay d) :
    Rate (7/2) (coordinateLaplacian 𝒈 coulomb) := by
  have h (i j : I₃) :
      Rate (7/2) (fun z => ∑ k, coordinateChristoffel 𝒈 z k i j * partialDerivative k coulomb z) :=
    Rate.sum _ fun k => (gamma hd k i j).times (partial_rate k) (by norm_num)
  have hr (i j : I₃) : Rate (7/2) (fun z => correction 𝒈 z i j) :=
    Rate.sub ((entry (defect hd) i j).times (second_rate i j) (by norm_num))
      ((entry (inverse hd) i j).times (h i j) (by norm_num))
  apply (Rate.sum Finset.univ fun i => Rate.sum Finset.univ (hr i)).congr
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (3:ℝ)] with y hy
  exact (laplace_eq _ hy).symm

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
