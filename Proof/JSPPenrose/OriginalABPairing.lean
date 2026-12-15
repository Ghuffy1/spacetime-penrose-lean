module

public import JSPPenrose.OriginalProfileFields
public import JSPPenrose.IntrinsicRegularity
public import ProfileEstimates.FixedPointFieldEquation

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def frameCoefficient (data : SmoothInitialData M)
    (frame : SpatialIndex → SpatialVectorField M) (point : M) (index : SpatialIndex) :
    SpatialTangent point →L[ℝ] ℝ :=
  ∑ column, (data.frameGram frame point)⁻¹ index column •
    (data.metric.inner point).flip (frame column point)

theorem frameCoefficient_apply_eq (data : SmoothInitialData M)
    {frame : SpatialIndex → SpatialVectorField M} {neighborhood : Set M}
    (hframe : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ frame neighborhood)
    {point : M} (hpoint : point ∈ neighborhood) (field : SpatialVectorField M)
    (index : SpatialIndex) :
    data.frameCoefficient frame point index (field point) = hframe.coeff index point (field point) := by
  symm
  simpa only [frameCoefficient, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct] using
    congrFun (data.frameCoefficients_eq_inverse_gram hframe hpoint field) index


end
end JSPPenrose.SmoothInitialData

namespace JSPPenrose.IntrinsicFixedProfileSecondMap

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open CoupledWarp ManifoldMixedGraph
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


theorem slopeNormSq_nonneg (data : SmoothInitialData M) (function : M → ℝ) (point : M) :
    0 ≤ slopeNormSq data function point := data.metric_nonneg point _
theorem principalTensor_apply (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) (first second : SpatialTangent point) :
    principalTensor data prescribed function scale hscale point first second =
      data.metric.inner point first second - correction data prescribed function scale hscale point *
        mvfderiv (I := 𝓡∂ 3) function point first * mvfderiv (I := 𝓡∂ 3) function point second := by
  simp only [principalTensor, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_assoc]

theorem tensorDrift_pairing (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) (vector : SpatialTangent point) :
    data.metric.inner point (tensorDrift data prescribed function scale hscale point) vector =
      data.secondFundamentalForm point (slopeVector data prescribed function scale hscale point) vector -
        correction data prescribed function scale hscale point *
          data.secondFundamentalForm point (slopeVector data prescribed function scale hscale point)
            (data.gradient function point) * mvfderiv (I := 𝓡∂ 3) function point vector := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let raised := MetricContraction.raiseIndex (data.secondFundamentalForm point)
    (slopeVector data prescribed function scale hscale point)
  have hprincipal : data.metric.inner point
      (tensorDrift data prescribed function scale hscale point) vector =
        principalTensor data prescribed function scale hscale point raised vector := by
    change inner ℝ (MetricContraction.raiseIndex
      (principalTensor data prescribed function scale hscale point) raised) vector = _
    exact MetricContraction.raiseIndex_inner _ _ _
  have hmetric : data.metric.inner point raised vector =
      data.secondFundamentalForm point (slopeVector data prescribed function scale hscale point) vector := by
    change inner ℝ (MetricContraction.raiseIndex (data.secondFundamentalForm point)
      (slopeVector data prescribed function scale hscale point)) vector = _
    exact MetricContraction.raiseIndex_inner _ _ _
  have hderivative : mvfderiv (I := 𝓡∂ 3) function point raised =
      data.secondFundamentalForm point (slopeVector data prescribed function scale hscale point)
        (data.gradient function point) := by
    rw [← data.gradient_pairing, data.metric.symm]
    change inner ℝ (MetricContraction.raiseIndex (data.secondFundamentalForm point)
      (slopeVector data prescribed function scale hscale point)) (data.gradient function point) = _
    exact MetricContraction.raiseIndex_inner _ _ _
  rw [hprincipal, principalTensor_apply, hmetric, hderivative]


end
end JSPPenrose.IntrinsicFixedProfileSecondMap

