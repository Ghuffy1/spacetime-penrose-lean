import JSPPenrose.TwistRaising
import JSPPenrose.TwistTraceExchange

/-! Divergence of a raised curvature contraction and of the derivative along a second field. -/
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

def tr {x : X} (L : SpatialTangent x →L[ℝ] SpatialTangent x) :=
  LinearMap.trace ℝ (SpatialTangent x) L.toLinearMap

lemma trace_sum {ι : Type*} [Fintype ι] (d : SmoothInitialData X) (x : X) :
    letI : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    ∀ (e : OrthonormalBasis ι ℝ (SpatialTangent x))
      (L : SpatialTangent x →L[ℝ] SpatialTangent x),
      tr L = ∑ i, d.metric.inner x (L (e i)) (e i) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  intro e L
  rw [tr, LinearMap.trace_eq_sum_inner _ e]
  exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _

lemma divergence_sum {ι : Type*} [Fintype ι] (d : SmoothInitialData X) (x : X) :
    letI : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    ∀ (e : OrthonormalBasis ι ℝ (SpatialTangent x)) (V : SpatialVectorField X),
      d.vectorDivergence V x = ∑ i, d.metric.inner x (d.connection V x (e i)) (e i) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  intro e V
  exact trace_sum d x e (d.connection V x)

lemma divergence_raised (h : Regular V) (x : X) :
    d.vectorDivergence (raised d V) x = d.intrinsicDivergence x (V x) +
      tr ((shape d x).comp (d.connection V x)) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let e := stdOrthonormalBasis ℝ (SpatialTangent x)
  rw [divergence_sum d x e,d.intrinsicDivergence_eq_sum x e,trace_sum d x e,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [raised_deriv h,comp_apply,shape_pair,d.secondFundamentalDerivative_symmetric x _ (V x)]

lemma divergence_transport (h : Regular V) (hw : Regular W) (x : X) :
    d.vectorDivergence (d.covariantDerivative V W) x =
      mvfderiv (I := 𝓡∂ 3) (d.vectorDivergence W) x (V x) +
      tr ((d.connection W x).comp (d.connection V x)) + d.ricciValue x (W x) (V x) := by
  rw [divergence_exchange d (h x) (hw x),tr]
  ring

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
