import JSPPenrose.MirrorData

/-! The reflection of the smooth double is an isometry reversing the second fundamental form. -/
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

theorem metric_value (hz : z ∈ (D.port s).source) (v w : SpatialTangent z) :
    D.doubled.metric.inner z v w = data.metric.inner (D.port s z)
      (mfderiv I₃ I₃ (D.port s) z v) (mfderiv I₃ I₃ (D.port s) z w) :=
  congrArg (fun h => h v w) (D.even_eq hz)

theorem tensor_value (hz : z ∈ (D.port s).source) (v w : SpatialTangent z) :
    D.doubled.secondFundamentalForm z v w = (signData data s).secondFundamentalForm (D.port s z)
      (mfderiv I₃ I₃ (D.port s) z v) (mfderiv I₃ I₃ (D.port s) z w) :=
  congrArg (fun h => h v w) (D.odd_eq hz)

theorem metric_even (z : D.Double) (v w : SpatialTangent z) :
    D.doubled.metric.inner (D.reflect z) (mfderiv I₃ I₃ D.reflect z v)
      (mfderiv I₃ I₃ D.reflect z w) = D.doubled.metric.inner z v w := by
  obtain ⟨s,hz⟩ := D.port_cover z
  rw [D.metric_value ((D.reflect_mem z s).mpr hz),D.metric_value hz]
  let B : M → SpatialPoint → SpatialPoint → ℝ := fun p v w => data.metric.inner p v w
  have he := congr (congr (congrArg B (D.port_at_reflect z s)) (D.port_derivative s z hz v))
    (D.port_derivative s z hz w)
  exact he

theorem tensor_odd (z : D.Double) (v w : SpatialTangent z) :
    D.doubled.secondFundamentalForm (D.reflect z) (mfderiv I₃ I₃ D.reflect z v)
      (mfderiv I₃ I₃ D.reflect z w) = -D.doubled.secondFundamentalForm z v w := by
  obtain ⟨s,hz⟩ := D.port_cover z
  rw [D.tensor_value ((D.reflect_mem z s).mpr hz),D.tensor_value hz,sign_flip]
  let B : M → SpatialPoint → SpatialPoint → ℝ :=
    fun p v w => (signData data s).secondFundamentalForm p v w
  exact congrArg Neg.neg (congr (congr (congrArg B (D.port_at_reflect z s))
    (D.port_derivative s z hz v)) (D.port_derivative s z hz w))

def reflection : SheetReflection D.doubled :=
  ⟨D.reflect,D.reflect_twice,D.reflect_smooth,D.metric_even,D.tensor_odd⟩

end MirrorCollar

end JSPPenrose.FixedProfileJet.ExhaustionData
