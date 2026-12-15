import JSPPenrose.FarFieldReversal

/-! Coordinate identities for the tensor path and its trace reversal at spatial infinity. -/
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

include h

lemma stress_coordinates :
    e.tensorComponents (Z.stressForm d) =ᶠ[𝓕] polar p := by
  filter_upwards [h] with z hz
  ext i j
  change Z.stressForm d (e.chart.symm z) (𝐶.inverseDifferential z (ℯ i))
    (𝐶.inverseDifferential z (ℯ j)) = _
  rw [Z.stressForm_value,hz,polar_value]

lemma tensor_uniform :
    ∀ᶠ z in 𝓕, ∀ s, e.tensorInCoordinates (𝑫 s) z = (𝒌 + s • shiftTensor 𝒈 p) z := by
  filter_upwards [stress_coordinates h,far_target e] with z hz ht s
  ext i j
  change 𝒌 z i j + s * (e.tensorComponents (Z.stressForm d) z i j -
    d.intrinsicTrace (Z.stressForm d) (e.chart.symm z) / 2 * 𝒈 z i j) =
    𝒌 z i j + s * shiftTensor 𝒈 p z i j
  rw [e.intrinsicTrace_eq_coordinates d _ ht,JSPPenrose.tensorTrace,hz]
  simp only [shiftTensor,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,JSPPenrose.tensorTrace]
  ring

lemma tensor_change (s : ℝ) :
    e.tensorInCoordinates (𝑫 s) =ᶠ[𝓕] 𝒌 + s • shiftTensor 𝒈 p :=
  (tensor_uniform h).mono fun _ hz => hz s

lemma momentum_uniform :
    ∀ᶠ z in 𝓕, ∀ s, e.tensorInCoordinates (𝑫 s).traceReversedData z =
      (e.tensorInCoordinates d.traceReversedData + s • polar p) z := by
  filter_upwards [h,far_target e] with z hz ht s
  ext i j
  have he (D₀ : SmoothInitialData X) :
      e.tensorInCoordinates D₀.traceReversedData z i j =
      e.tensorInCoordinates D₀ z i j - JSPPenrose.tensorTrace (e.metricInCoordinates D₀)
        (e.tensorInCoordinates D₀) z * e.metricInCoordinates D₀ z i j := by
    rw [← e.tensorComponents_secondFundamentalForm D₀,← e.intrinsicTrace_eq_coordinates _ _ ht]
    rfl
  rw [he,Pi.add_apply,Matrix.add_apply,he,Dyads.reversed_row Z d s ht i j,hz]
  rfl

end FarField
end Robinson.Normalization
end JSPPenrose.FixedProfileJet.ExhaustionData
