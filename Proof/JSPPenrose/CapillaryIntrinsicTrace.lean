module

public import JSPPenrose.CoupledSpatialFluxSmooth
public import JSPPenrose.IntrinsicWeightedForm
public import JSPPenrose.IntrinsicConormalExtension
public import JSPPenrose.Hessian

/-! The intrinsic geometric trace used by the first capillary equation. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CapillaryTrace

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open CoupledWarp
open scoped BigOperators ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

def slopeNormSq (data : SmoothInitialData M) (function : M → ℝ) (point : M) : ℝ :=
  data.metric.inner point (data.gradient function point) (data.gradient function point)

def height (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) : ℝ :=
  profileHeight scale hscale (prescribed point, Real.sqrt (slopeNormSq data function point))

def correction (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) : ℝ :=
  ((profileSlope scale (height data prescribed function scale hscale point) + 4) /
    normSquareResponse (profileLapse scale) (height data prescribed function scale hscale point)
      (slopeNormSq data function point)) *
    normSquareFluxWeight (profileLapse scale) (height data prescribed function scale hscale point)
      (slopeNormSq data function point) ^ 2

def fluxWeight (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) : ℝ :=
  normSquareFluxWeight (profileLapse scale) (height data prescribed function scale hscale point)
    (slopeNormSq data function point)

def sumTensor (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) : IntrinsicTensorField M := fun point =>
  data.secondFundamentalForm point +
    fluxWeight data prescribed function scale hscale point • data.hessianTensor function point

def traceValue (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) : M → ℝ := fun point =>
  data.intrinsicTrace data.secondFundamentalForm point +
    fluxWeight data prescribed function scale hscale point * data.laplacian function point -
      correction data prescribed function scale hscale point *
        (data.secondFundamentalForm point (data.gradient function point) (data.gradient function point) +
          fluxWeight data prescribed function scale hscale point *
            data.hessianTensor function point (data.gradient function point) (data.gradient function point))

theorem traceValue_eq_sumTensor (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) :
    traceValue data prescribed function scale hscale point =
      data.intrinsicTrace (sumTensor data prescribed function scale hscale) point -
        correction data prescribed function scale hscale point *
          sumTensor data prescribed function scale hscale point
            (data.gradient function point) (data.gradient function point) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  simp only [traceValue, sumTensor, SmoothInitialData.intrinsicTrace,
    MetricContraction.trace_add, MetricContraction.trace_smul, SmoothInitialData.laplacian,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

end
end JSPPenrose.CapillaryTrace
