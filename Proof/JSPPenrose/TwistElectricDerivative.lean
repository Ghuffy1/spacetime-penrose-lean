import JSPPenrose.TwistEquations

/-! Cancellation of the undifferentiated test vector in the spatial twist divergence. -/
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

lemma electric_deriv (R : Potentials d) (v w : SpatialTangent x) :
    d.metric.inner x (d.connection (electric R) x v) w =
      d.hessianTensor R.u x v w + d.secondFundamentalDerivative x v (R.Y x) w +
      d.secondFundamentalForm x (d.connection R.Y x v) w := by
  rw [electric,d.connection.isCovariantDerivativeOnUniv.add
    ((d.gradient_smooth (R.lapse x)).mdifferentiableAt (by simp))
    ((raised_regular d R.shift x).mdifferentiableAt (by simp)),add_apply,
    map_add (d.metric.inner x),add_apply,raised_deriv R.shift,d.hessianTensor_apply,add_assoc]

def source (R : Potentials d) (x : X) (v : SpatialTangent x) :=
  -tau d x * mvfderiv (I := 𝓡∂ 3) R.u x v + d.ricciValue x (R.Y x) v +
    R.u x * d.momentumCovector x v + mvfderiv (I := 𝓡∂ 3) R.u x (shape d x v)

namespace Equations
variable (H : Equations R)
include H

lemma shift_pair (v : SpatialTangent x) :
    d.metric.inner x (d.connection R.Y x (raised d R.Y x)) v +
    d.secondFundamentalForm x (R.Y x) (d.connection R.Y x v) +
    2 * R.u x * d.secondFundamentalForm x (shape d x (R.Y x)) v = 0 := by
  simpa only [raised,shape_pair] using H.first x (shape d x (R.Y x)) v

lemma du_rotate (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) R.u x (rotation R x v) =
      -d.metric.inner x (d.connection R.Y x (d.gradient R.u x)) v -
        R.u x * mvfderiv (I := 𝓡∂ 3) R.u x (shape d x v) := by
  rw [← d.gradient_pairing,d.metric.symm,H.skew x v (d.gradient R.u x),rotation_pair,
    d.tensor_symmetric x _ v,← shape_pair,d.metric.symm x (shape d x v),d.gradient_pairing]
  ring

theorem flux_cancel (v : SpatialTangent x) :
    d.metric.inner x (d.connection (electric R) x (R.Y x)) v -
      d.metric.inner x (d.connection R.Y x (electric R x)) v -
      R.u x * tau d x * d.metric.inner x (electric R x) v -
      R.u x * source R x v - mvfderiv (I := 𝓡∂ 3) R.u x (rotation R x v) = 0 := by
  rw [electric_deriv,electric_pair,Potentials.force,H.du_rotate,source,electric,Pi.add_apply,
    map_add (d.connection R.Y x),map_add (d.metric.inner x),add_apply]
  linear_combination H.second x (R.Y x) v - H.shift_pair v + (1/2) * (H.active x).ricci v

end Equations
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
