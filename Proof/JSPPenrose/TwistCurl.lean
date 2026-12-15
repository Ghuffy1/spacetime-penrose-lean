import JSPPenrose.TwistSmallTails

/-! Relate the smooth twist current to the exterior derivative of the shift divided by the Killing norm. -/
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

def curlNumerator (R : Potentials d) {x : X} (v w : SpatialTangent x) :=
  R.N x * (d.metric.inner x (d.connection R.Y x v) w -
    d.metric.inner x (d.connection R.Y x w) v) -
    mvfderiv (I := 𝓡∂ 3) R.N x v * d.metric.inner x (R.Y x) w +
    mvfderiv (I := 𝓡∂ 3) R.N x w * d.metric.inner x (R.Y x) v

namespace Equations
variable (H : Equations R)
include H

lemma curl_identity (v w : SpatialTangent x) :
    R.u x * curlNumerator R v w =
      -2 * R.N x * d.metric.inner x (q R x v) w +
      2 * d.metric.inner x (current R x) v * d.metric.inner x (R.Y x) w -
      2 * d.metric.inner x (current R x) w * d.metric.inner x (R.Y x) v := by
  rw [curlNumerator,H.angular_skew]
  simp only [q,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul]
  linear_combination -d.metric.inner x (R.Y x) w * H.moment v +
    d.metric.inner x (R.Y x) v * H.moment w

lemma curl_axis (hu : 0 < R.u x) (w : SpatialTangent x) :
    curlNumerator R (R.Y x) w = -2 * R.u x * d.metric.inner x (current R x) w := by
  apply mul_left_cancel₀ hu.ne'
  rw [H.curl_identity,H.orthogonal,Potentials.N,current,flux_value]
  ring

lemma curl_flux (hu : 0 < R.u x) (v w : SpatialTangent x) :
    2 * R.u x * R.N x * d.metric.inner x (q R x v) w =
      -(R.u x ^ 2) * curlNumerator R v w +
      d.metric.inner x (R.Y x) v * curlNumerator R (R.Y x) w -
      curlNumerator R (R.Y x) v * d.metric.inner x (R.Y x) w := by
  rw [H.curl_axis hu w,H.curl_axis hu v]
  linear_combination R.u x * H.curl_identity v w

end Equations
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
