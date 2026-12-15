import JSPPenrose.StationaryMomentum

/-! Reduction of the metric adjoint with the unit-ball transport correction and the conformal divergence. -/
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

local notation "δ" => mvfderiv (I := 𝓡∂ 3)


def MetricCoefficient (R : Potentials d) (x : X) (v w : SpatialTangent x) : ℝ :=
  d.hessianTensor R.u x v w - d.laplacian R.u x * d.metric.inner x v w -
  R.u x * d.ricciValue x v w + 2 * R.u x *
    (d.secondFundamentalForm x (shape d x v) w - tau d x * d.secondFundamentalForm x v w) +
  R.u x * d.intrinsicEnergyDensity x * d.metric.inner x v w +
  (d.secondFundamentalDerivative x (R.Y x) v w +
    d.secondFundamentalForm x (d.connection R.Y x v) w +
    d.secondFundamentalForm x v (d.connection R.Y x w)) -
  d.vectorDivergence R.Y x * d.secondFundamentalForm x v w -
  (δ (tau d) x (R.Y x) + tr ((shape d x).comp (d.connection R.Y x))) * d.metric.inner x v w -
  (d.metric.inner x (R.Y x) v * d.momentumCovector x w +
    d.metric.inner x (R.Y x) w * d.momentumCovector x v) / 2

structure Adjoint (R : Potentials d)  : Prop extends MomentumTest R where
  nonnegative : ∀ x, 0 ≤ R.u x
  active : ∀ x, Saturated R x
  conformal : ∀ x, d.vectorDivergence (electric R) x = 0
  metric : ∀ x v w, MetricCoefficient R x v w = 0

namespace Adjoint
variable (H : Adjoint R)
include H

lemma scalar (x : X) :
    d.laplacian R.u x + δ (tau d) x (R.Y x) =
      R.u x * (d.intrinsicEnergyDensity x + d.intrinsicTensorNormSq d.secondFundamentalForm x) := by
  have hs := H.conformal x
  have hg := (d.gradient_smooth (R.lapse x)).mdifferentiableAt (by simp)
  have hk := (raised_regular d R.shift x).mdifferentiableAt (by simp)
  have hh : d.vectorDivergence (d.gradient R.u) x = d.laplacian R.u x := by
    let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    let e := stdOrthonormalBasis ℝ (SpatialTangent x)
    rw [divergence_sum d x e,d.laplacian_eq_sum _ x e]
    rfl
  rw [electric,d.vectorDivergence_add hg hk,hh,divergence_raised R.shift,H.toMomentumTest.shape_trace] at hs
  have he := (H.active x).2.2
  rw [d.momentumCovector_apply] at he
  unfold tau
  linear_combination hs - he

theorem equations : Equations R := by
  refine ⟨H.active,H.toMomentumTest.first,?_,H.scalar⟩
  intro x v w
  have h := H.metric x v w
  unfold MetricCoefficient at h
  rw [H.toMomentumTest.div_shift,H.toMomentumTest.shape_trace] at h
  linear_combination h + d.metric.inner x v w * H.scalar x

end Adjoint
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
