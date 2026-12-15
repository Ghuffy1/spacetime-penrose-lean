import JSPPenrose.FarFieldConnection

/-! The divergence-free Euclidean tensor leaves a metric error of order seven halves. -/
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

def gammaCost (M Q : TensorField) (z : E) (a b i : I₃) :=
  (∑ c, coordinateChristoffel M z c a b * Q z c i) +
    ∑ c, coordinateChristoffel M z c a i * Q z b c

def remainder (M Q : TensorField) (z : E) (a b i : I₃) :=
  ((M z)⁻¹ - 1) a b * partialDerivative a (fun y => Q y b i) z -
    (M z)⁻¹ a b * gammaCost M Q z a b i

lemma remainder_eq (M Q : TensorField) (z : E) (i : I₃) :
    tensorDivergence M Q z i =
      (∑ a, partialDerivative a (fun y => Q y a i) z) + ∑ a, ∑ b, remainder M Q z a b i := by
  rw [tensorDivergence,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have he : partialDerivative a (fun y => Q y a i) z =
      ∑ b, (1:CovariantTensor) a b * partialDerivative a (fun y => Q y b i) z := by
    simp [Matrix.one_apply]
  conv_rhs => lhs;rw [he]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [remainder,gammaCost,Matrix.sub_apply]
  ring

lemma cost_rate (hd : e.HasRequiredDecay d) (p : E) (a b i : I₃) :
    Rate (7/2) (fun z => gammaCost 𝒈 (polar p) z a b i) := by
  have h := Rate.value (polar_decay p)
  exact Rate.add
    (Rate.sum _ fun c => (gamma hd c a b).times (entry h c i) (by norm_num))
    (Rate.sum _ fun c => (gamma hd c a i).times (entry h b c) (by norm_num))

lemma momentum_rate (hd : e.HasRequiredDecay d) (p : E) (i : I₃) :
    Rate (7/2) (fun z => tensorDivergence 𝒈 (polar p) z i) := by
  have h := Rate.first (polar_decay p) le_rfl
  have hs := (polar_reg p).differentiable (by simp)
  have hr (a b : I₃) : Rate (7/2) (fun z => remainder 𝒈 (polar p) z a b i) :=
    Rate.sub ((entry (defect hd) a b).times
      (entry_partial h (Eventually.of_forall hs) a b i) (by norm_num))
      ((entry (inverse hd) a b).times (cost_rate hd p a b i) (by norm_num))
  apply (Rate.sum Finset.univ fun a => Rate.sum Finset.univ (hr a)).congr
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (3:ℝ)] with z hz
  rw [remainder_eq,div hz,zero_add]

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
