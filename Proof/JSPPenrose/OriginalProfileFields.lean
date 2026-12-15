module

public import WeakPenrose.CoupledProfileHeight
public import WeakPenrose.CoupledNormSquareDerivative
public import JSPPenrose.IntrinsicContractions
public import JSPPenrose.Hessian
public import JSPPenrose.ContinuousIntrinsicCompactLoad

@[expose] public section
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.IntrinsicFixedProfileSecondMap
noncomputable section
open CoupledWarp Bundle FiberBundle Filter Manifold MeasureTheory Set ManifoldMixedGraph
open scoped ContDiff Manifold Topology
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance originalFieldsMeasurableSpace : MeasurableSpace M := borel M
local instance originalFieldsBorelSpace : BorelSpace M := ⟨rfl⟩
def slopeNormSq (data : SmoothInitialData M) (function : M → ℝ) (point : M) : ℝ :=
  data.metric.inner point (data.gradient function point) (data.gradient function point)

def height (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) : ℝ :=
  profileHeight scale hscale (prescribed point, Real.sqrt (slopeNormSq data function point))

def denominator (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) : ℝ :=
  1 + profileLapse scale (height data prescribed function scale hscale point) ^ 2 *
    slopeNormSq data function point

def conformalWeight (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) : ℝ :=
  Real.exp (2 * height data prescribed function scale hscale point) *
    profileLapse scale (height data prescribed function scale hscale point) *
      Real.sqrt (denominator data prescribed function scale hscale point)
def correction (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) : ℝ :=
  ((profileSlope scale (height data prescribed function scale hscale point) + 4) /
    normSquareResponse (profileLapse scale) (height data prescribed function scale hscale point)
      (slopeNormSq data function point)) *
    normSquareFluxWeight (profileLapse scale) (height data prescribed function scale hscale point)
      (slopeNormSq data function point) ^ 2

def principalTensor (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) : IntrinsicTensorField M := fun point =>
  data.metric.inner point - correction data prescribed function scale hscale point •
    (mvfderiv (I := 𝓡∂ 3) function point).smulRight (mvfderiv (I := 𝓡∂ 3) function point)
def fluxWeight (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) : ℝ :=
  normSquareFluxWeight (profileLapse scale) (height data prescribed function scale hscale point)
    (slopeNormSq data function point)

def slopeVector (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) : SpatialVectorField M := fun point =>
  fluxWeight data prescribed function scale hscale point • data.gradient function point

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

def tensorDrift (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) : SpatialVectorField M := fun point =>
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  MetricContraction.raiseIndex (principalTensor data prescribed function scale hscale point)
    (MetricContraction.raiseIndex (data.secondFundamentalForm point)
      (slopeVector data prescribed function scale hscale point))

def vectorLoad (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (homotopy : ℝ) : SpatialVectorField M := fun point =>
  (max (1 - homotopy) 0 * conformalWeight data prescribed function scale hscale point) •
    tensorDrift data prescribed function scale hscale point
def boundaryLoad (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (homotopy : ℝ)
    (boundaryWeight : M → ℝ) (switch : ℝ → ℝ) : BoundaryPoint M → ℝ := fun point =>
  min 1 (4 - homotopy) * conformalWeight data prescribed function scale hscale point.val *
    (1 - (1 - max (1 - homotopy) 0) * switch (height data prescribed function scale hscale point.val)) *
      (-data.boundaryUnitNormal.meanCurvature point +
        data.metric.inner point.val (slopeVector data prescribed function scale hscale point.val)
          (data.boundaryUnitNormal.value point) *
          (traceValue data prescribed function scale hscale point.val -
            data.boundarySurface.embedded.tangentialTrace data point (data.boundaryUnitNormal.value point)) -
        boundaryWeight point.val * (denominator data prescribed function scale hscale point.val)⁻¹ -
        (1 - max (1 - homotopy) 0) *
          data.metric.inner point.val (tensorDrift data prescribed function scale hscale point.val)
            (data.boundaryUnitNormal.value point))
def differenceTensor (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) : IntrinsicTensorField M := fun point =>
  sumTensor data prescribed function scale hscale point +
    profileSlope scale (height data prescribed function scale hscale point) •
      (((mvfderiv (I := 𝓡∂ 3) (height data prescribed function scale hscale) point).smulRight
        ((data.metric.inner point) (slopeVector data prescribed function scale hscale point))) +
      ((mvfderiv (I := 𝓡∂ 3) (height data prescribed function scale hscale) point).smulRight
        ((data.metric.inner point) (slopeVector data prescribed function scale hscale point))).flip)

def quadratic (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) : M → ℝ := fun point =>
  (data.intrinsicTensorNormSq (differenceTensor data prescribed function scale hscale) point -
      data.intrinsicTrace (differenceTensor data prescribed function scale hscale) point ^ 2) / 2 +
    2 * (differenceTensor data prescribed function scale hscale point
        (slopeVector data prescribed function scale hscale point)
        (data.gradient (height data prescribed function scale hscale) point) -
      data.intrinsicTrace (differenceTensor data prescribed function scale hscale) point *
        data.metric.inner point (slopeVector data prescribed function scale hscale point)
          (data.gradient (height data prescribed function scale hscale) point)) +
    4 * (profileSlope scale (height data prescribed function scale hscale point) + 1) *
      (data.metric.inner point (data.gradient (height data prescribed function scale hscale) point)
          (data.gradient (height data prescribed function scale hscale) point) -
        data.metric.inner point (slopeVector data prescribed function scale hscale point)
          (data.gradient (height data prescribed function scale hscale) point) ^ 2) +
    traceValue data prescribed function scale hscale point *
      (traceValue data prescribed function scale hscale point +
        ((profileSlope scale (height data prescribed function scale hscale point) + 4) /
          normSquareResponse (profileLapse scale) (height data prescribed function scale hscale point)
            (slopeNormSq data function point)) *
          sumTensor data prescribed function scale hscale point
            (slopeVector data prescribed function scale hscale point)
            (slopeVector data prescribed function scale hscale point) +
        2 * (profileSlope scale (height data prescribed function scale hscale point) + 1) *
          data.metric.inner point (slopeVector data prescribed function scale hscale point)
            (data.gradient (height data prescribed function scale hscale) point))

def scalarLoad (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (homotopy delta capillarity epsilon penaltySize : ℝ)
    (sourceWeight penaltyZero penaltyOne : M → ℝ) (penalty : ℝ → ℝ) : M → ℝ := fun point =>
  min 1 (4 - homotopy) * conformalWeight data prescribed function scale hscale point *
    (delta * quadratic data prescribed function scale hscale point + sourceWeight point +
      delta * capillarity * profileLapse scale (height data prescribed function scale hscale point) *
        slopeNormSq data function point / Real.sqrt (denominator data prescribed function scale hscale point) -
      penalty (scale * (height data prescribed function scale hscale point + epsilon)) * penaltySize *
        (penaltyZero point + (1 - (denominator data prescribed function scale hscale point)⁻¹) * penaltyOne point))
def boundaryLoadExtension (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (homotopy : ℝ)
    (boundaryWeight : M → ℝ) (switch : ℝ → ℝ) (point : M) : ℝ := by
  classical
  exact if hpoint : point ∈ (𝓡∂ 3).boundary M then
    boundaryLoad data prescribed function scale hscale homotopy boundaryWeight switch ⟨point, hpoint⟩ else 0

end
end JSPPenrose.IntrinsicFixedProfileSecondMap
