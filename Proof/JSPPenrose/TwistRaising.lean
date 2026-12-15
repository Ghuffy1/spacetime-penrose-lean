import JSPPenrose.StationaryPotentials

/-! Raising one index of the second fundamental form and differentiating the resulting vector field. -/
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

def shape (d : SmoothInitialData X) (x : X) : SpatialTangent x →L[ℝ] SpatialTangent x :=
  letI : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  MetricContraction.raiseIndex (d.secondFundamentalForm x)

def raised (d : SmoothInitialData X) (V : SpatialVectorField X) : SpatialVectorField X :=
  fun x => shape d x (V x)

lemma shape_pair (v w : SpatialTangent x) :
    d.metric.inner x (shape d x v) w = d.secondFundamentalForm x v w := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  exact MetricContraction.raiseIndex_inner (d.secondFundamentalForm x) v w

lemma raised_pair : d.metric.inner x (raised d V x) (W x) =
    d.secondFundamentalForm x (V x) (W x) := shape_pair _ _

lemma raised_regular (d : SmoothInitialData X) (h : Regular V) : Regular (raised d V) := by
  intro point
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : X → Type _) :=
    ⟨d.metric.inner, d.metric.contMDiff, fun _ _ _ => rfl⟩
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) X := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 X)
  let : IsManifold (𝓡∂ 3) ((∞ : ℕ∞ω) + 1) X := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) ∞ X)
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : X → Type _) point
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt SpatialPoint _ point
  apply d.section_smooth_of_metric_pairings hframe trivialization.open_baseSet hpoint
  intro index
  simp only [raised,shape_pair]
  exact tensorEvaluation_smoothAt d.tensor_smooth.contMDiffAt (h point)
    (hframe.contMDiffAt trivialization.open_baseSet hpoint index)

lemma raised_deriv (h : Regular V) (u w : SpatialTangent x) :
    d.metric.inner x (d.connection (raised d V) x u) w =
      d.secondFundamentalDerivative x u (V x) w +
      d.secondFundamentalForm x (d.connection V x u) w := by
  let W := extend SpatialPoint w
  have hw : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun z => TotalSpace.mk' SpatialPoint z (W z)) x := by
    exact contMDiffAt_extend (𝓡∂ 3) SpatialPoint w (k := ∞)
  have he := d.connection_metricDerivative_zero u
    ((raised_regular d h x).mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp))
  have ht := d.secondFundamentalDerivative_apply u ((h x).mdifferentiableAt (by simp))
    (hw.mdifferentiableAt (by simp))
  have hx : W x = w := by simp [W]
  unfold tensorDerivativeOnFields at he ht
  simp only [raised,shape_pair,hx] at he ht
  linarith only [he,ht]

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
