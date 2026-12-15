import JSPPenrose.OrbitPullData
import JSPPenrose.OrbitStatic

/-! Transport of the full covariant derivative of the physical second fundamental form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson
open SmoothInitialData SmoothFlow FiberBundle ContinuousLinearMap

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {y : M} {d : SmoothInitialData X} {g : SmoothInitialData M} {i : M → X}
  {U V W : SpatialVectorField X}

set_option maxHeartbeats 2500000

open Twist LocalMetric
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "φ" => mfderiv (𝓡∂ 3) (𝓡∂ 3) i


namespace Preserves
variable (H : Preserves g d i)
include H


lemma derivative_fields (hv : FieldAt V (i y)) (hw : FieldAt W (i y))
    (u : SpatialTangent y) :
    g.secondFundamentalDerivative y u (pull i V y) (pull i W y) =
      d.secondFundamentalDerivative (i y) (φ y u) (V (i y)) (W (i y)) := by
  have he : Orbit.K g (pull i V) (pull i W) = Orbit.K d V W ∘ i := by
    funext z
    rw [Orbit.K,H.tensor,H.toLocalMetric.push_pull,H.toLocalMetric.push_pull]
    rfl
  have h := Orbit.K_derivative g (H.toLocalMetric.reg hv) (H.toLocalMetric.reg hw) u
  rw [he,mvfderiv_comp_apply y ((Orbit.K_reg d hv hw).mdifferentiableAt (by simp))
    ((H.smooth y).mdifferentiableAt (by simp)),Orbit.K_derivative d hv hw,H.tensor,H.tensor,
    H.toLocalMetric.push_pull,H.toLocalMetric.push_pull,
    H.toLocalMetric.connection hv,H.toLocalMetric.connection hw] at h
  linarith only [h]

lemma derivative (u v w : SpatialTangent y) :
    g.secondFundamentalDerivative y u v w =
      d.secondFundamentalDerivative (i y) (φ y u) (φ y v) (φ y w) := by
  obtain ⟨V,he,hv⟩ := Orbit.nearby_field (φ y v)
  obtain ⟨W,ha,hw⟩ := Orbit.nearby_field (φ y w)
  have hb : pull i V y = v := (H.toLocalMetric.invertible y).injective
    ((H.toLocalMetric.push_pull V y).trans he)
  have hc : pull i W y = w := (H.toLocalMetric.invertible y).injective
    ((H.toLocalMetric.push_pull W y).trans ha)
  have h := H.derivative_fields hv.self_of_nhds hw.self_of_nhds u
  rwa [he,ha,hb,hc] at h

end Preserves
end Robinson
end JSPPenrose.FixedProfileJet.ExhaustionData
