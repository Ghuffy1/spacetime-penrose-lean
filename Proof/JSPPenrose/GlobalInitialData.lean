module

public import JSPPenrose.TensorPositivity
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
Intrinsic initial data on a smooth three-manifold with boundary.
The metric is a smooth positive-definite form on the actual tangent bundle.
Asymptotic charts below identify the complement of a compact set with a full
Euclidean exterior. Metric completeness, decay and the constraint equations
are additional conditions in the full target.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff Topology Bundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

abbrev SpatialTangent (x : M) := TangentSpace (𝓡∂ 3) x

abbrev IntrinsicTensorField (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] :=
  ∀ x : M, SpatialTangent x →L[ℝ] SpatialTangent x →L[ℝ] ℝ

structure SmoothInitialData (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] where
  metric : ContMDiffRiemannianMetric (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _)
  secondFundamentalForm : IntrinsicTensorField M
  tensor_symmetric : ∀ (x : M) (v w : SpatialTangent x),
    secondFundamentalForm x v w = secondFundamentalForm x w v
  tensor_smooth : ContMDiff (𝓡∂ 3)
    ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
    (fun x => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
      x (secondFundamentalForm x))
  compact_boundary : IsCompact ((𝓡∂ 3).boundary M)

namespace SmoothInitialData

theorem metric_nonneg (data : SmoothInitialData M) (x : M) (v : SpatialTangent x) :
    0 ≤ data.metric.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (data.metric.pos x v hv).le

def tangentNorm (data : SmoothInitialData M) (x : M) (v : SpatialTangent x) : ℝ :=
  Real.sqrt (data.metric.inner x v v)

theorem tangentNorm_nonneg (data : SmoothInitialData M) (x : M) (v : SpatialTangent x) :
    0 ≤ data.tangentNorm x v :=
  Real.sqrt_nonneg _

@[simp] theorem tangentNorm_zero (data : SmoothInitialData M) (x : M) :
    data.tangentNorm x 0 = 0 := by
  simp [tangentNorm]

theorem tangentNorm_sq (data : SmoothInitialData M) (x : M) (v : SpatialTangent x) :
    (data.tangentNorm x v) ^ 2 = data.metric.inner x v v :=
  Real.sq_sqrt (data.metric_nonneg x v)

theorem tangentNorm_eq_zero_iff (data : SmoothInitialData M) (x : M)
    (v : SpatialTangent x) : data.tangentNorm x v = 0 ↔ v = 0 := by
  constructor
  · intro h
    by_contra hv
    have hpositive := data.metric.pos x v hv
    have hsquare := data.tangentNorm_sq x v
    rw [h] at hsquare
    linarith
  · rintro rfl
    exact data.tangentNorm_zero x

def timeReverse (data : SmoothInitialData M) : SmoothInitialData M where
  metric := data.metric
  secondFundamentalForm := -data.secondFundamentalForm
  tensor_symmetric x v w := by
    simp only [Pi.neg_apply, neg_apply]
    exact congrArg Neg.neg (data.tensor_symmetric x v w)
  tensor_smooth := ContMDiff.neg_section data.tensor_smooth
  compact_boundary := data.compact_boundary

theorem tangentNorm_eq_bundle_norm (data : SmoothInitialData M) (x : M)
    (v : SpatialTangent x) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    data.tangentNorm x v = ‖v‖ := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  change data.tangentNorm x v = ‖v‖
  rw [norm_eq_sqrt_real_inner]
  rfl

end SmoothInitialData

namespace SmoothInitialData

variable [T2Space M]

local instance : LocallyCompactSpace M :=
  Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)

/-- The distance structure induced by the specified metric, using lengths of paths. -/
@[reducible] def metricEMetricSpace (data : SmoothInitialData M) : EMetricSpace M :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  letI : IsContinuousRiemannianBundle SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  EMetricSpace.ofRiemannianMetric (𝓡∂ 3) M

/-- Completeness is measured using the distance induced by this metric. -/
def IsComplete (data : SmoothInitialData M) : Prop :=
  letI : EMetricSpace M := data.metricEMetricSpace
  CompleteSpace M

theorem metricEMetricSpace_edist (data : SmoothInitialData M) (x y : M) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) :=
      ⟨data.metric.toRiemannianMetric⟩
    letI : EMetricSpace M := data.metricEMetricSpace
    edist x y = riemannianEDist (𝓡∂ 3) x y := by
  rfl

@[simp] theorem isComplete_timeReverse (data : SmoothInitialData M) :
    data.timeReverse.IsComplete ↔ data.IsComplete := Iff.rfl

end SmoothInitialData

/-- A smooth Euclidean coordinate chart on an open part of the manifold. -/
structure SmoothCoordinateChart (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] where
  chart : OpenPartialHomeomorph M SpatialPoint
  chart_smooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ chart chart.source
  inverse_smooth : ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞ chart.symm chart.target

namespace SmoothCoordinateChart

theorem chart_differentiable (coordinateChart : SmoothCoordinateChart M) :
    coordinateChart.chart.MDifferentiable (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) :=
  ⟨coordinateChart.chart_smooth.mdifferentiableOn (by simp),
    coordinateChart.inverse_smooth.mdifferentiableOn (by simp)⟩

def inverseDifferential (coordinateChart : SmoothCoordinateChart M) (x : SpatialPoint) :
    SpatialPoint →L[ℝ] SpatialTangent (coordinateChart.chart.symm x) :=
  mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) coordinateChart.chart.symm x

theorem inverseDifferential_injective (coordinateChart : SmoothCoordinateChart M) {x : SpatialPoint}
    (hx : x ∈ coordinateChart.chart.target) : Function.Injective (coordinateChart.inverseDifferential x) := by
  have hleft : Function.LeftInverse
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) coordinateChart.chart (coordinateChart.chart.symm x))
      (coordinateChart.inverseDifferential x) := by
    intro v
    have h := congrArg (fun f => f v) (coordinateChart.chart_differentiable.comp_symm_deriv hx)
    exact h
  exact hleft.injective

def metricInCoordinates (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M) :
    TensorField :=
  fun x i j => data.metric.inner (coordinateChart.chart.symm x)
    (coordinateChart.inverseDifferential x (spatialDirection i))
    (coordinateChart.inverseDifferential x (spatialDirection j))

def tensorInCoordinates (coordinateChart : SmoothCoordinateChart M) (data : SmoothInitialData M) :
    TensorField :=
  fun x i j => data.secondFundamentalForm (coordinateChart.chart.symm x)
    (coordinateChart.inverseDifferential x (spatialDirection i))
    (coordinateChart.inverseDifferential x (spatialDirection j))

theorem metricInCoordinates_symmetric (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (x : SpatialPoint) (i j : SpatialIndex) :
    coordinateChart.metricInCoordinates data x i j = coordinateChart.metricInCoordinates data x j i :=
  data.metric.symm _ _ _

theorem tensorInCoordinates_symmetric (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (x : SpatialPoint) (i j : SpatialIndex) :
    coordinateChart.tensorInCoordinates data x i j = coordinateChart.tensorInCoordinates data x j i :=
  data.tensor_symmetric _ _ _

theorem metricInCoordinates_posDef (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    (coordinateChart.metricInCoordinates data x).PosDef := by
  let derivative := coordinateChart.inverseDifferential x
  let form := (data.metric.inner (coordinateChart.chart.symm x)).toBilinForm.comp
    derivative.toLinearMap derivative.toLinearMap
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hinjective := coordinateChart.inverseDifferential_injective hx
  have hsymm : form.IsSymm := ⟨fun v w => data.metric.symm _ _ _⟩
  have hpositive : form.toQuadraticMap.PosDef := by
    intro v hv
    change 0 < data.metric.inner (coordinateChart.chart.symm x) (derivative v) (derivative v)
    apply data.metric.pos
    intro hzero
    apply hv
    exact hinjective (by simpa [derivative] using hzero)
  have hmatrix :=
    (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix basis form hsymm).mp hpositive
  have hcoordinates : form.toMatrix basis = coordinateChart.metricInCoordinates data x := by
    ext i j
    simp [form, basis, derivative, metricInCoordinates, spatialDirection,
      LinearMap.BilinForm.toMatrix_apply, EuclideanSpace.basisFun_apply]
  rwa [hcoordinates] at hmatrix

theorem coordinateMomentumNormSq_nonneg (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    0 ≤ momentumNormSq (coordinateChart.metricInCoordinates data)
      (coordinateChart.tensorInCoordinates data) x :=
  momentumNormSq_nonneg (coordinateChart.metricInCoordinates_posDef data hx)

theorem coordinateTensorNormSq_nonneg (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ coordinateChart.chart.target) :
    0 ≤ tensorNormSq (coordinateChart.metricInCoordinates data)
      (coordinateChart.tensorInCoordinates data) x :=
  tensorNormSq_nonneg (coordinateChart.metricInCoordinates_posDef data hx)

@[simp] theorem metricInCoordinates_timeReverse (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) :
    coordinateChart.metricInCoordinates data.timeReverse = coordinateChart.metricInCoordinates data := rfl

@[simp] theorem tensorInCoordinates_timeReverse (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) :
    coordinateChart.tensorInCoordinates data.timeReverse = -coordinateChart.tensorInCoordinates data := by
  rfl

end SmoothCoordinateChart

structure AsymptoticEnd (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] where
  compactSet : Set M
  compactSet_isCompact : IsCompact compactSet
  boundary_subset : (𝓡∂ 3).boundary M ⊆ compactSet
  radius : ℝ
  radius_pos : 0 < radius
  chart : OpenPartialHomeomorph M SpatialPoint
  chart_source : chart.source = compactSetᶜ
  chart_target : chart.target = {x : SpatialPoint | radius < ‖x‖}
  chart_smooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ chart chart.source
  inverse_smooth : ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞ chart.symm chart.target

def AsymptoticEnd.toSmoothCoordinateChart (endChart : AsymptoticEnd M) :
    SmoothCoordinateChart M where
  chart := endChart.chart
  chart_smooth := endChart.chart_smooth
  inverse_smooth := endChart.inverse_smooth

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem chart_differentiable (endChart : AsymptoticEnd M) :
    endChart.chart.MDifferentiable (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) :=
  SmoothCoordinateChart.chart_differentiable (coordinateChart := endChart.toSmoothCoordinateChart)

def inverseDifferential (endChart : AsymptoticEnd M) (x : SpatialPoint) :
    SpatialPoint →L[ℝ] SpatialTangent (endChart.chart.symm x) :=
  SmoothCoordinateChart.inverseDifferential (coordinateChart := endChart.toSmoothCoordinateChart)
    (x := x)

theorem inverseDifferential_injective (endChart : AsymptoticEnd M) {x : SpatialPoint}
    (hx : x ∈ endChart.chart.target) : Function.Injective (endChart.inverseDifferential x) :=
  SmoothCoordinateChart.inverseDifferential_injective
    (coordinateChart := endChart.toSmoothCoordinateChart) (x := x) (hx := hx)

def metricInCoordinates (endChart : AsymptoticEnd M) (data : SmoothInitialData M) :
    TensorField :=
  SmoothCoordinateChart.metricInCoordinates (coordinateChart := endChart.toSmoothCoordinateChart)
    (data := data)

def tensorInCoordinates (endChart : AsymptoticEnd M) (data : SmoothInitialData M) :
    TensorField :=
  SmoothCoordinateChart.tensorInCoordinates (coordinateChart := endChart.toSmoothCoordinateChart)
    (data := data)

theorem metricInCoordinates_symmetric (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (x : SpatialPoint) (i j : SpatialIndex) :
    endChart.metricInCoordinates data x i j = endChart.metricInCoordinates data x j i :=
  SmoothCoordinateChart.metricInCoordinates_symmetric
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data) (x := x) (i := i) (j := j)

theorem tensorInCoordinates_symmetric (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (x : SpatialPoint) (i j : SpatialIndex) :
    endChart.tensorInCoordinates data x i j = endChart.tensorInCoordinates data x j i :=
  SmoothCoordinateChart.tensorInCoordinates_symmetric
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data) (x := x) (i := i) (j := j)

theorem metricInCoordinates_posDef (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    (endChart.metricInCoordinates data x).PosDef :=
  SmoothCoordinateChart.metricInCoordinates_posDef
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data) (x := x) (hx := hx)

theorem coordinateMomentumNormSq_nonneg (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    0 ≤ momentumNormSq (endChart.metricInCoordinates data)
      (endChart.tensorInCoordinates data) x :=
  SmoothCoordinateChart.coordinateMomentumNormSq_nonneg
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data) (x := x) (hx := hx)

theorem coordinateTensorNormSq_nonneg (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {x : SpatialPoint} (hx : x ∈ endChart.chart.target) :
    0 ≤ tensorNormSq (endChart.metricInCoordinates data)
      (endChart.tensorInCoordinates data) x :=
  SmoothCoordinateChart.coordinateTensorNormSq_nonneg
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data) (x := x) (hx := hx)

@[simp] theorem metricInCoordinates_timeReverse (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) :
    endChart.metricInCoordinates data.timeReverse = endChart.metricInCoordinates data :=
  SmoothCoordinateChart.metricInCoordinates_timeReverse
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data)

@[simp] theorem tensorInCoordinates_timeReverse (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) :
    endChart.tensorInCoordinates data.timeReverse = -endChart.tensorInCoordinates data :=
  SmoothCoordinateChart.tensorInCoordinates_timeReverse
    (coordinateChart := endChart.toSmoothCoordinateChart) (data := data)

end AsymptoticEnd


end

end JSPPenrose
