import JSPPenrose.TwistInterior

/-! Two identities for the normal current, with and without the spatial projection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

namespace Equations
variable (H : Equations R)
include H

lemma projected_contraction (hu : 0 < R.u x) {v : SpatialTangent x}
    (h : ∀ w, d.metric.inner x v w = mvfderiv (I := 𝓡∂ 3) R.N x w -
      (mvfderiv (I := 𝓡∂ 3) R.N x (R.Y x) / R.u x ^ 2) * d.metric.inner x (R.Y x) w) :
    2 * R.u x * mvfderiv (I := 𝓡∂ 3) R.N x (current R x) =
      R.N x * (2 * R.u x * R.force x v) - R.u x ^ 2 * d.metric.inner x v v := by
  have hc := h (current R x)
  rw [d.metric.symm x v,d.metric.symm x (R.Y x),H.orthogonal,mul_zero,sub_zero] at hc
  rw [← hc,← electric_pair,h v,H.derivative_shift]
  have he := H.moment v
  field_simp
  linear_combination he

lemma normal_contraction (x : X) :
    2 * R.u x * mvfderiv (I := 𝓡∂ 3) R.N x (current R x) =
      R.N x * (2 * R.u x * R.force x (d.gradient R.N x)) -
      R.u x ^ 2 * mvfderiv (I := 𝓡∂ 3) R.N x (d.gradient R.N x) +
      mvfderiv (I := 𝓡∂ 3) R.N x (R.Y x) ^ 2 := by
  have he := H.moment (d.gradient R.N x)
  rw [d.metric.symm x (R.Y x),d.metric.symm x (current R x),
    d.gradient_pairing,d.gradient_pairing,H.derivative_shift] at he
  rw [← electric_pair,H.derivative_shift]
  linear_combination (R.u x) * he

end Equations
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
