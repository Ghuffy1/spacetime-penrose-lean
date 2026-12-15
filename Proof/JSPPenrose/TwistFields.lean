import JSPPenrose.TwistTraceProduct
import JSPPenrose.MetricDivergenceProduct

/-! The smooth spatial flux for a stationary Killing field, without division by its norm. -/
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

variable (R : Potentials d)

def electric : SpatialVectorField X := d.gradient R.u + raised d R.Y

def rotation (x : X) : SpatialTangent x →L[ℝ] SpatialTangent x :=
  d.connection R.Y x + R.u x • shape d x

def angular (V : SpatialVectorField X) : SpatialVectorField X :=
  d.covariantDerivative V R.Y + R.u • raised d V

def pair (d : SmoothInitialData X) (V W : SpatialVectorField X) (x : X) :=
  d.metric.inner x (V x) (W x)

def q (x : X) (v : SpatialTangent x) : SpatialTangent x :=
  d.metric.inner x (electric R x) v • R.Y x -
    d.metric.inner x (R.Y x) v • electric R x - R.u x • rotation R x v

def flux (V : SpatialVectorField X) : SpatialVectorField X :=
  pair d (electric R) V • R.Y - pair d R.Y V • electric R - R.u • angular R V

lemma electric_pair (v : SpatialTangent x) :
    d.metric.inner x (electric R x) v = R.force x v := by
  rw [electric,Pi.add_apply,map_add (d.metric.inner x),add_apply,
    d.gradient_pairing,raised,shape_pair,Potentials.force]

lemma rotation_pair (v w : SpatialTangent x) :
    d.metric.inner x (rotation R x v) w =
      d.metric.inner x (d.connection R.Y x v) w + R.u x * d.secondFundamentalForm x v w := by
  rw [rotation,add_apply,smul_apply,map_add (d.metric.inner x),add_apply,
    map_smul (d.metric.inner x),smul_apply,smul_eq_mul,shape_pair]

lemma angular_value (V : SpatialVectorField X) (x : X) :
    angular R V x = rotation R x (V x) := rfl

lemma flux_value (V : SpatialVectorField X) (x : X) :
    flux R V x = q R x (V x) := rfl

lemma electric_reg : Regular (electric R) :=
  fun x => (d.gradient_smooth (R.lapse x)).add_section (raised_regular d R.shift x)

lemma angular_reg (h : Regular V) : Regular (angular R V) :=
  fun x => (d.connection_apply_smooth (h x) (R.shift x)).add_section
    ((R.lapse x).smul_section (raised_regular d h x))

lemma pair_reg (d : SmoothInitialData X) (h : Regular V) (hw : Regular W) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (pair d V W) :=
  fun x => tensorEvaluation_smoothAt d.metric.contMDiff.contMDiffAt (h x) (hw x)

lemma flux_reg (h : Regular V) : Regular (flux R V) :=
  fun x => (((pair_reg d (electric_reg R) h x).smul_section (R.shift x)).sub_section
    ((pair_reg d R.shift h x).smul_section (electric_reg R x))).sub_section
      ((R.lapse x).smul_section (angular_reg R h x))

lemma derivative_pair (h : Regular V) (hw : Regular W) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) (pair d V W) x v =
      d.metric.inner x (d.connection V x v) (W x) +
      d.metric.inner x (V x) (d.connection W x v) := by
  have he := d.connection_metricDerivative_zero v
    ((h x).mdifferentiableAt (by simp)) ((hw x).mdifferentiableAt (by simp))
  unfold tensorDerivativeOnFields at he
  unfold pair
  linarith only [he]

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
