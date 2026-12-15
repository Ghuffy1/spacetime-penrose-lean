import JSPPenrose.TwistEquations

/-! The first and scalar Killing equations force the electric divergence to vanish. -/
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

lemma div_shift (x : X) : d.vectorDivergence R.Y x = -(R.u x * tau d x) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let e := stdOrthonormalBasis ℝ (SpatialTangent x)
  rw [divergence_sum d x e,tau,d.intrinsicTrace_eq_sum _ _ e,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := H.first x (e i) (e i)
  rw [d.metric.symm x (e i)] at h
  linarith only [h]

lemma grad_shift (v : SpatialTangent x) :
    mvfderiv (I := 𝓡∂ 3) (d.vectorDivergence R.Y) x v =
    -(R.u x * mvfderiv (I := 𝓡∂ 3) (tau d) x v + tau d x * mvfderiv (I := 𝓡∂ 3) R.u x v) := by
  have he : d.vectorDivergence R.Y = -(R.u * tau d) := funext H.div_shift
  have hu := (R.lapse x).mdifferentiableAt (by simp)
  have ht := (tau_reg d x).mdifferentiableAt (by simp)
  rw [he,mvfderiv_neg,mvfderiv_mul hu ht]
  simp only [neg_apply,add_apply,smul_apply,smul_eq_mul]

lemma shape_trace (x : X) :
    tr ((shape d x).comp (d.connection R.Y x)) =
      -(R.u x * d.intrinsicTensorNormSq d.secondFundamentalForm x) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let e := stdOrthonormalBasis ℝ (SpatialTangent x)
  have hz := cancel_skew d x e _ (shape d x) (H.skew x)
    (fun v w => by rw [shape_pair,shape_pair,d.tensor_symmetric])
  rw [trace_sum d x e,← shape_square d x e,Finset.mul_sum,eq_neg_iff_add_eq_zero,
    ← Finset.sum_add_distrib,← hz]
  apply Finset.sum_congr rfl
  intro i _
  rw [comp_apply,shape_pair,d.tensor_symmetric,← shape_pair,d.metric.symm x (shape d x (e i))]
  rw [rotation,add_apply,smul_apply,map_add (d.metric.inner x),add_apply,
    map_smul (d.metric.inner x),smul_apply,smul_eq_mul]

theorem balance (x : X) : d.vectorDivergence (electric R) x = 0 := by
  have hg := (d.gradient_smooth (R.lapse x)).mdifferentiableAt (by simp)
  have hk := (raised_regular d R.shift x).mdifferentiableAt (by simp)
  have hh : d.vectorDivergence (d.gradient R.u) x = d.laplacian R.u x := by
    let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    let e := stdOrthonormalBasis ℝ (SpatialTangent x)
    rw [divergence_sum d x e,d.laplacian_eq_sum _ x e]
    rfl
  rw [electric,d.vectorDivergence_add hg hk,hh,divergence_raised R.shift,H.shape_trace]
  have he := (H.active x).2.2
  rw [d.momentumCovector_apply] at he
  have hs := H.scalar x
  unfold tau at hs
  linear_combination hs + he

end Equations
end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
