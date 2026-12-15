import JSPPenrose.FarFieldPower
import JSPPenrose.FarFieldPolarDivergence

/-! Exterior rates for the inverse metric and the connection coefficients. -/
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

variable {M Q : TensorField}

lemma entry (h : Rate r M) (j k : I₃) : Rate r (fun z => M z j k) :=
  h.dominated (Eventually.of_forall fun _ => Matrix.norm_apply_le_norm _)

lemma entry_partial (h : Rate r (D M))
    (hs : ∀ᶠ z in 𝓕, DifferentiableAt ℝ M z) (i j k : I₃) :
    Rate r (partialDerivative i fun z => M z j k) :=
  h.dominated (hs.mono fun _ hy => norm_partialDerivative_tensorEntry_le hy i j k)

lemma inverse (hd : e.HasRequiredDecay d) :
    Rate 0 (fun z => (𝒈 z)⁻¹) := by
  apply Rate.bound (C:=2)
  filter_upwards [inverse_bound hd] with z hz
  simpa using hz

lemma defect (hd : e.HasRequiredDecay d) :
    Rate (1/2) (fun z => (𝒈 z)⁻¹ - 1) := by
  obtain ⟨q,hq,C,_,R,_,_,hb⟩ := e.exists_inverseMetric_and_connection_decay d hd
  apply Rate.le (r:=q) _ hq.le
  apply Rate.bound (C:=C)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with z hz
  exact (hb z hz).1

lemma deriv_inverse (hd : e.HasRequiredDecay d) :
    Rate (3/2) (D fun z => (𝒈 z)⁻¹) := by
  obtain ⟨q,hq,C,_,R,_,_,hb⟩ := e.exists_connection_derivative_decay d hd
  apply Rate.le (r:=q+1) _ (by linarith)
  apply Rate.bound (C:=C)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with z hz
  exact (hb z hz).2.1

lemma gamma (hd : e.HasRequiredDecay d) (i j k : I₃) :
    Rate (3/2) (fun z => coordinateChristoffel 𝒈 z i j k) := by
  obtain ⟨q,hq,C,_,R,_,_,hb⟩ := e.exists_connection_derivative_decay d hd
  apply Rate.le (r:=q+1) _ (by linarith)
  apply Rate.bound (C:=C)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with z hz
  exact ((hb z hz).2.2 i j k).1

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
