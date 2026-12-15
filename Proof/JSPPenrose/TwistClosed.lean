import JSPPenrose.TwistEnergy

/-! A zero of the smooth twist flux forces the derivative symmetry for the normalized shift. -/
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

lemma angular_skew (v w : SpatialTangent x) :
    d.metric.inner x (d.connection R.Y x v) w - d.metric.inner x (d.connection R.Y x w) v =
      2 * d.metric.inner x (rotation R x v) w := by
  have he := H.skew x v w
  rw [rotation_pair,rotation_pair,d.tensor_symmetric x w] at he
  rw [rotation_pair]
  linarith only [he]

theorem closed (hu : 0 < R.u x) (hv : Vanishes R x) (v w : SpatialTangent x) :
    R.N x * (d.metric.inner x (d.connection R.Y x v) w -
      d.metric.inner x (d.connection R.Y x w) v) =
      mvfderiv (I := 𝓡∂ 3) R.N x v * d.metric.inner x (R.Y x) w -
      mvfderiv (I := 𝓡∂ 3) R.N x w * d.metric.inner x (R.Y x) v := by
  have hq := congrArg (fun z => d.metric.inner x z w) (hv v)
  simp only [q,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,map_zero,zero_apply] at hq
  have hh (z : SpatialTangent x) := H.moment z
  simp only [current,flux_value,hv (R.Y x),map_zero,zero_apply,mul_zero,sub_zero] at hh
  apply mul_left_cancel₀ hu.ne'
  rw [H.angular_skew]
  linear_combination -2 * R.N x * hq - d.metric.inner x (R.Y x) w * hh v +
    d.metric.inner x (R.Y x) v * hh w

end Equations
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
