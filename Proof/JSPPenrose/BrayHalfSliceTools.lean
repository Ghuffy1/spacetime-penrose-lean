import JSPPenrose.RegularLevelSurface
import JSPPenrose.ManifoldSurfaceArea
import JSPPenrose.CoordinateNormalFlux

/-! Spatial slice notation and differential identities adapted from
ConstantSliceArea and ParametricLevelManifoldChart, restricted to the local
chart facts needed by coarea. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.BrayHalf.FlatSlice
open Filter Function Manifold Matrix MeasureTheory Set
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise Topology
def parametrization (height : ℝ) (point : SurfacePoint) : SpatialPoint :=
  BoundaryModel.split (point, height)

theorem joint_contDiff :
    ContDiff ℝ ∞ (fun pair : ℝ × SurfacePoint => parametrization pair.1 pair.2) :=
  BoundaryModel.split.contDiff.comp (contDiff_snd.prodMk contDiff_fst)

theorem hasFDerivAt (height : ℝ) (point : SurfacePoint) :
    HasFDerivAt (parametrization height) BoundaryModel.inclusion point := by
  have h := BoundaryModel.split.hasFDerivAt.comp point
    ((hasFDerivAt_id point).prodMk (hasFDerivAt_const height point))
  simpa +instances only [Function.comp_def, id_eq, BoundaryModel.inclusion,
    ContinuousLinearMap.inl] using! h

theorem contDiff (height : ℝ) : ContDiff ℝ ∞ (parametrization height) :=
  joint_contDiff.comp (contDiff_const.prodMk contDiff_id)

theorem recovery (height : ℝ) : LeftInverse BoundaryModel.projection (parametrization height) := by
  intro point
  ext index
  rfl

theorem isEmbedding (height : ℝ) : Topology.IsEmbedding (parametrization height) :=
  (recovery height).isEmbedding BoundaryModel.projection.continuous (contDiff height).continuous

def areaDensity (metric : TensorField) (height : ℝ) (point : SurfacePoint) : ℝ :=
  Real.sqrt (Matrix.det (fun row column : Fin 2 =>
    metric (parametrization height point) row.succ column.succ))


variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
def spatialLevelChart {function : M → ℝ} {point : M}
    (original : RegularLevelSurface.LevelChart function point) : SmoothCoordinateChart M where
  chart := original.chart.trans BoundaryModel.split.toHomeomorph.toOpenPartialHomeomorph
  chart_smooth := (BoundaryModel.split.toContinuousLinearMap.contMDiff.comp_contMDiffOn
    original.chart_smooth).mono inter_subset_left
  inverse_smooth := original.inverse_smooth.comp
    BoundaryModel.split.symm.toContinuousLinearMap.contMDiff.contMDiffOn (fun _ hpoint => hpoint.2)

theorem spatialLevelChart_height {function : M → ℝ} {point : M}
    (original : RegularLevelSurface.LevelChart function point) {other : M}
    (hother : other ∈ (spatialLevelChart original).chart.source) :
    (spatialLevelChart original).chart other 0 = function other :=
  original.height_eq other hother.1


end JSPPenrose.BrayHalf.FlatSlice

namespace JSPPenrose.SmoothCoordinateChart
open Filter Function Manifold Matrix MeasureTheory Set BrayHalf
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise Topology

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
def braySliceDomain (chart : SmoothCoordinateChart M) (height : ℝ) : Set SurfacePoint :=
  FlatSlice.parametrization height ⁻¹' chart.chart.target

def braySliceParametrization (chart : SmoothCoordinateChart M) (height : ℝ)
    (point : SurfacePoint) : M :=
  chart.chart.symm (FlatSlice.parametrization height point)

theorem isOpen_braySliceDomain (chart : SmoothCoordinateChart M) (height : ℝ) :
    IsOpen (chart.braySliceDomain height) :=
  chart.chart.open_target.preimage (FlatSlice.contDiff height).continuous

theorem braySliceParametrization_smooth (chart : SmoothCoordinateChart M) (height : ℝ) :
    ContMDiffOn (𝓡 2) (𝓡∂ 3) ∞ (chart.braySliceParametrization height)
      (chart.braySliceDomain height) :=
  chart.inverse_smooth.comp (FlatSlice.contDiff height).contMDiff.contMDiffOn
    (fun _ hpoint => hpoint)

theorem braySliceParametrization_differential (chart : SmoothCoordinateChart M)
    (height : ℝ) {point : SurfacePoint} (hpoint : point ∈ chart.braySliceDomain height) :
    mfderiv (𝓡 2) (𝓡∂ 3) (chart.braySliceParametrization height) point =
      (chart.inverseDifferential (FlatSlice.parametrization height point)).comp
        BoundaryModel.inclusion := by
  have hinverse := (chart.inverse_smooth _ hpoint).contMDiffAt
    (chart.chart.open_target.mem_nhds hpoint)
  change mfderiv (𝓡 2) (𝓡∂ 3)
    (chart.chart.symm ∘ FlatSlice.parametrization height) point = _
  rw [mfderiv_comp point (hinverse.mdifferentiableAt (by simp))
    ((FlatSlice.hasFDerivAt height point).differentiableAt.mdifferentiableAt),
    mfderiv_eq_fderiv, (FlatSlice.hasFDerivAt height point).fderiv]
  apply ContinuousLinearMap.ext
  intro vector
  rfl

theorem braySliceParametrization_differential_injective (chart : SmoothCoordinateChart M)
    (height : ℝ) {point : SurfacePoint} (hpoint : point ∈ chart.braySliceDomain height) :
    Injective (mfderiv (𝓡 2) (𝓡∂ 3) (chart.braySliceParametrization height) point) := by
  rw [chart.braySliceParametrization_differential height hpoint]
  apply (chart.inverseDifferential_injective hpoint).comp
  intro first second hequal
  have h := congrArg BoundaryModel.projection hequal
  change BoundaryModel.projection (BoundaryModel.inclusion first) =
    BoundaryModel.projection (BoundaryModel.inclusion second) at h
  rw [BoundaryModel.projection_inclusion, BoundaryModel.projection_inclusion] at h
  exact h

theorem braySliceParametrization_isEmbedding (chart : SmoothCoordinateChart M) (height : ℝ) :
    Topology.IsEmbedding (fun point : chart.braySliceDomain height =>
      chart.braySliceParametrization height point.val) :=
  chart.chart.symm.isEmbedding_restrict.comp
    (((FlatSlice.isEmbedding height).comp Topology.IsEmbedding.subtypeVal).codRestrict
      chart.chart.target (fun point => point.property))


theorem braySliceParametrization_areaDensity (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (height : ℝ) {point : SurfacePoint}
    (hpoint : point ∈ chart.braySliceDomain height) :
    data.parametricAreaDensity (chart.braySliceParametrization height) point =
      FlatSlice.areaDensity (chart.metricInCoordinates data) height point := by
  have hgram : data.parametricMetricGram (chart.braySliceParametrization height) point =
      fun row column : Fin 2 => chart.metricInCoordinates data
        (FlatSlice.parametrization height point) row.succ column.succ := by
    ext row column
    rw [SmoothInitialData.parametricMetricGram, chart.braySliceParametrization_differential height hpoint]
    change data.metric.inner (chart.braySliceParametrization height point)
      (chart.inverseDifferential (FlatSlice.parametrization height point)
        (BoundaryModel.inclusion (EuclideanSpace.basisFun (Fin 2) ℝ row)))
      (chart.inverseDifferential (FlatSlice.parametrization height point)
        (BoundaryModel.inclusion (EuclideanSpace.basisFun (Fin 2) ℝ column))) = _
    rw [BoundaryModel.inclusion_basis row, BoundaryModel.inclusion_basis column]
    rfl
  change Real.sqrt (data.parametricMetricGram (chart.braySliceParametrization height) point).det = _
  exact congrArg (fun matrix : Matrix (Fin 2) (Fin 2) ℝ => Real.sqrt matrix.det) hgram


end JSPPenrose.SmoothCoordinateChart
