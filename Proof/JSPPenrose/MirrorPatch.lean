import JSPPenrose.MirrorIsometry

/-! Actual matching charts for the first sheet and for the time-reversed sheet. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior RestCorrection
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {U F V K : Set M} {p q : M}

open SheetDouble
namespace MirrorCollar
variable (D : MirrorCollar data U) {s t : Bool} {z : D.Double} {x : closure U}

local notation "I₃" => (𝓡∂ 3)

theorem sign_metric (data : SmoothInitialData M) (s : Bool) :
    (signData data s).metric = data.metric := by cases s <;> rfl

theorem inverse_velocity (hp : p ∈ (D.port s).target) (v : SpatialTangent p) :
    (mfderiv I₃ I₃ (D.port s) ((D.port s).symm p)
      (mfderiv I₃ I₃ (D.port s).symm p v) : SpatialPoint) = v :=
  strip_chart_inverse (H:=(D.port s).symm) (D.port_back s) (D.port_smooth s) hp v

def patch (s : Bool) : CommonPatch D.doubled (signData data s) where
  map := D.port s
  smooth := D.port_smooth s
  back := D.port_back s
  metric := by
    intro p hp v w
    rw [D.metric_value ((D.port s).map_target hp),sign_metric]
    let B : M → SpatialPoint → SpatialPoint → ℝ := fun p v w => data.metric.inner p v w
    have he := congr (congr (congrArg B ((D.port s).right_inv hp)) (D.inverse_velocity hp v))
      (D.inverse_velocity hp w)
    exact he
  tensor := by
    intro p hp v w
    rw [D.tensor_value ((D.port s).map_target hp)]
    let B : M → SpatialPoint → SpatialPoint → ℝ :=
      fun p v w => (signData data s).secondFundamentalForm p v w
    have he := congr (congr (congrArg B ((D.port s).right_inv hp)) (D.inverse_velocity hp v))
      (D.inverse_velocity hp w)
    exact he

def original : CommonPatch D.doubled data := D.patch false
def opposite : CommonPatch D.doubled data.timeReverse := D.patch true

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
