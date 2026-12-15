import JSPPenrose.OrbitPullRicci

/-! Pullback of the gradient, Hessian and the shape operator, including its trace. -/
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
namespace LocalMetric
variable (H : LocalMetric g d i)

open Twist
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "φ" => mfderiv (𝓡∂ 3) (𝓡∂ 3) i

include H


lemma differential (u : X → ℝ) (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u)
    (v : SpatialTangent y) : δ (u ∘ i) y v = δ u (i y) (φ y v) :=
  mvfderiv_comp_apply y ((hu _).mdifferentiableAt (by simp))
    ((H.smooth y).mdifferentiableAt (by simp)) _

lemma gradient (u : X → ℝ) (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) :
    g.gradient (u ∘ i) = pull i (d.gradient u) := by
  funext y
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨g.metric.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  change g.metric.inner y _ w = g.metric.inner y _ w
  rw [g.gradient_pairing,H.differential u hu,H.metric,H.push_pull,d.gradient_pairing]

lemma hessian (u : X → ℝ) (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u)
    (v w : SpatialTangent y) :
    g.hessianTensor (u ∘ i) y v w = d.hessianTensor u (i y) (φ y v) (φ y w) := by
  rw [g.hessianTensor_apply,d.hessianTensor_apply,H.gradient u hu,H.metric,
    H.connection (d.gradient_smooth (hu _))]

end LocalMetric

structure Preserves (g : SmoothInitialData M) (d : SmoothInitialData X) (i : M → X) : Prop
    extends LocalMetric g d i where
  tensor : ∀ y (v w : SpatialTangent y), g.secondFundamentalForm y v w =
    d.secondFundamentalForm (i y) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y v) (mfderiv (𝓡∂ 3) (𝓡∂ 3) i y w)

namespace Preserves
open Twist
local notation "φ" => mfderiv (𝓡∂ 3) (𝓡∂ 3) i
variable (H : Preserves g d i)
include H

lemma push_shape (v : SpatialTangent y) :
    φ y (shape g y v) = shape d (i y) (φ y v) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  obtain ⟨z,rfl⟩ := (H.toLocalMetric.invertible y).surjective w
  change d.metric.inner (i y) _ _ = d.metric.inner (i y) _ _
  rw [← H.metric,shape_pair,shape_pair,H.tensor]

omit H in
lemma shape_trace (d : SmoothInitialData X) (x : X) : tr (shape d x) = tau d x := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let e := stdOrthonormalBasis ℝ (SpatialTangent x)
  rw [trace_sum d x e,tau,d.intrinsicTrace_eq_sum _ _ e]
  simp_rw [shape_pair]

lemma mean (y : M) : tau g y = tau d (i y) := by
  rw [← shape_trace,← shape_trace]
  exact H.toLocalMetric.trace H.push_shape

end Preserves
end Robinson
end JSPPenrose.FixedProfileJet.ExhaustionData
