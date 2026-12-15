import JSPPenrose.TwistMatter
import JSPPenrose.TwistSums

/-! Original Killing equations, the saturated matter term, and the differentiated Killing norm. -/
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

def tau (d : SmoothInitialData X) := d.intrinsicTrace d.secondFundamentalForm

lemma tau_reg (d : SmoothInitialData X) : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (tau d) :=
  fun _ => d.intrinsicTrace_smoothAt d.tensor_smooth.contMDiffAt

structure Equations (R : Potentials d) : Prop where
  active : ∀ x, Saturated R x
  first : ∀ x (v w : SpatialTangent x), d.metric.inner x (d.connection R.Y x v) w +
    d.metric.inner x v (d.connection R.Y x w) + 2 * R.u x * d.secondFundamentalForm x v w = 0
  second : ∀ x (v w : SpatialTangent x),
    d.hessianTensor R.u x v w + d.secondFundamentalDerivative x (R.Y x) v w +
      d.secondFundamentalForm x (d.connection R.Y x v) w +
      d.secondFundamentalForm x v (d.connection R.Y x w) =
    R.u x * (d.ricciValue x v w + tau d x * d.secondFundamentalForm x v w -
      2 * d.secondFundamentalForm x (shape d x v) w) +
      (d.metric.inner x (R.Y x) v * d.momentumCovector x w +
       d.metric.inner x (R.Y x) w * d.momentumCovector x v) / 2
  scalar : ∀ x, d.laplacian R.u x + mvfderiv (I := 𝓡∂ 3) (tau d) x (R.Y x) =
    R.u x * (d.intrinsicEnergyDensity x + d.intrinsicTensorNormSq d.secondFundamentalForm x)

lemma derivative_N (R : Potentials d) (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) R.N x v = 2 * R.u x * mvfderiv (I := 𝓡∂ 3) R.u x v -
      2 * d.metric.inner x (d.connection R.Y x v) (R.Y x) := by
  have he : R.N = R.u * R.u - pair d R.Y R.Y := by
    funext y
    simp [Potentials.N,sq,pair]
  have hu := (R.lapse x).mdifferentiableAt (by simp)
  have hg := (pair_reg d R.shift R.shift x).mdifferentiableAt (by simp)
  rw [he,mvfderiv_sub (hu.mul hu) hg,mvfderiv_mul hu hu,sub_apply,derivative_pair R.shift R.shift,
    d.metric.symm x (R.Y x),add_apply,smul_apply,smul_eq_mul]
  ring

namespace Equations
variable (H : Equations R)
include H

lemma skew (x : X) : Skew d (rotation R x) := by
  intro v w
  have h := H.first x v w
  rw [d.metric.symm x v] at h
  rw [rotation_pair,rotation_pair,d.tensor_symmetric x w]
  linarith only [h]

lemma flux_skew (x : X) : Skew d (q R x) := by
  intro v w
  simp only [q,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul]
  rw [H.skew x v w]
  ring

lemma derivative (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) R.N x v =
      2 * R.u x * d.metric.inner x (electric R x) v +
      2 * d.metric.inner x (rotation R x (R.Y x)) v := by
  rw [derivative_N,electric_pair,Potentials.force,H.skew x (R.Y x) v,
    rotation_pair,d.tensor_symmetric x v]
  ring

lemma derivative_shift (x : X) :
    mvfderiv (I := 𝓡∂ 3) R.N x (R.Y x) =
      2 * R.u x * d.metric.inner x (electric R x) (R.Y x) := by
  rw [H.derivative]
  linarith only [H.skew x (R.Y x) (R.Y x)]

end Equations
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
