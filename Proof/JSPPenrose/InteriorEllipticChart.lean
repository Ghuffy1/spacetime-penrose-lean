module

public import JSPPenrose.InteriorEuclideanChart
public import JSPPenrose.EllipticCoordinateOperator
public import JSPPenrose.InteriorConnectivity

/-!
Every interior point has a smooth Euclidean chart for the intrinsic
Laplacian. Its principal coefficient is uniformly elliptic on compact
coordinate subsets, and its connection drift is smooth there.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def interiorSmoothCoordinateChart (center : M) : SmoothCoordinateChart M where
  chart := interiorEuclideanChart center
  chart_smooth := interiorEuclideanChart_smooth center
  inverse_smooth := interiorEuclideanChart_symm_smooth center

theorem mem_interiorSmoothCoordinateChart_source {center : M}
    (hcenter : (𝓡∂ 3).IsInteriorPoint center) :
    center ∈ (interiorSmoothCoordinateChart center).chart.source :=
  mem_interiorEuclideanChart_source hcenter

theorem interiorEuclideanChart_source_subset_interior (center : M) :
    (interiorEuclideanChart center).source ⊆ (𝓡∂ 3).interior M := by
  intro point hpoint
  rw [interiorEuclideanChart_source] at hpoint
  apply ((𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace 3) center) (by
      simpa only [extChartAt_source] using hpoint.1)).mpr
  exact hpoint.2

namespace SmoothCoordinateChart

theorem scalar_contDiffAt (coordinateChart : SmoothCoordinateChart M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target) :
    ContDiffAt ℝ ∞ (function ∘ coordinateChart.chart.symm) point := by
  exact ((hsmooth.contMDiffAt (x := coordinateChart.chart.symm point)).comp point
    (coordinateChart.inverse_smooth.contMDiffAt
      (coordinateChart.chart.open_target.mem_nhds hpoint))).contDiffAt

theorem metricEntry_contDiffAt (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (i j : SpatialIndex)
    {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target) :
    ContDiffAt ℝ ∞ (fun other => coordinateChart.metricInCoordinates data other i j) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint
      (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hsource := coordinateChart.chart.map_target hpoint
  have hentry := (coordinateChart.coordinateVector_smoothAt i hsource).inner_bundle
    (coordinateChart.coordinateVector_smoothAt j hsource)
  have hinverse := coordinateChart.inverse_smooth.contMDiffAt
    (coordinateChart.chart.open_target.mem_nhds hpoint)
  apply (hentry.comp point hinverse).contDiffAt.congr_of_eventuallyEq
  filter_upwards [coordinateChart.chart.open_target.mem_nhds hpoint] with other hother
  change coordinateChart.metricInCoordinates data other i j =
    data.metric.inner (coordinateChart.chart.symm other)
      (coordinateChart.coordinateVector i (coordinateChart.chart.symm other))
      (coordinateChart.coordinateVector j (coordinateChart.chart.symm other))
  rw [coordinateChart.coordinateVector_in_chart i hother,
    coordinateChart.coordinateVector_in_chart j hother]
  rfl

theorem metricInCoordinates_contDiffAt (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {point : SpatialPoint}
    (hpoint : point ∈ coordinateChart.chart.target) :
    ContDiffAt ℝ ∞ (coordinateChart.metricInCoordinates data) point := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  exact coordinateChart.metricEntry_contDiffAt data i j hpoint

theorem laplacian_eq_ellipticOperator (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target) :
    Elliptic.nondivOperator (coordinatePrincipal (coordinateChart.metricInCoordinates data))
        (coordinateLaplacianDrift (coordinateChart.metricInCoordinates data)) (fun _ => 0)
        (function ∘ coordinateChart.chart.symm) point =
      -data.laplacian function (coordinateChart.chart.symm point) := by
  have hformula := coordinateLaplacian_eq_ellipticOperator
    (coordinateChart.metricInCoordinates data) (fun _ => 0)
    (function ∘ coordinateChart.chart.symm) point
    ((coordinateChart.scalar_contDiffAt function hsmooth hpoint).of_le (by simp))
  simpa only [sub_zero, map_zero,
    ← coordinateChart.laplacian_eq_coordinates data function hsmooth hpoint] using hformula

theorem principal_uniformlyElliptic_on_compact (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (region : Set SpatialPoint)
    (hcompact : IsCompact region) (hnonempty : region.Nonempty)
    (hregion : region ⊆ coordinateChart.chart.target) :
    ∃ constant > 0, Elliptic.IsUniformlyElliptic
      (coordinatePrincipal (coordinateChart.metricInCoordinates data)) region constant :=
  coordinatePrincipal_uniformlyElliptic_on_compact (coordinateChart.metricInCoordinates data)
    region hcompact hnonempty
    (fun _ hpoint => coordinateChart.metricInCoordinates_contDiffAt data (hregion hpoint))
    (fun _ hpoint => coordinateChart.metricInCoordinates_posDef data (hregion hpoint))

end SmoothCoordinateChart

theorem coordinateLaplacianDrift_contDiffAt {metric : TensorField} {point : SpatialPoint}
    (hsmooth : ContDiffAt ℝ ∞ metric point) (hdet : (metric point).det ≠ 0) :
    ContDiffAt ℝ ∞ (coordinateLaplacianDrift metric) point := by
  have hinverse := contDiffAt_tensor_inverse hsmooth hdet
  have hcomponents : ContDiffAt ℝ ∞
      (fun other a => ∑ i, ∑ j, (metric other)⁻¹ i j *
        coordinateChristoffel metric other a i j) point := by
    apply contDiffAt_pi.mpr
    intro a
    apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    exact ((tensorEntryMap i j).contDiff.contDiffAt.comp point hinverse).mul
      (contDiffAt_coordinateChristoffel hsmooth hdet a i j)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : SpatialIndex => ℝ)).symm.contDiff.contDiffAt.comp
    point hcomponents

theorem trace_coordinatePrincipal (metric : TensorField) (point : SpatialPoint) :
    LinearMap.trace ℝ SpatialPoint
      (coordinatePrincipal metric point : SpatialPoint →ₗ[ℝ] SpatialPoint) =
      ∑ i, (metric point)⁻¹ i i := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun SpatialIndex ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  simp [coordinatePrincipal, EuclideanSpace.inner_single_left, Elliptic.matrixCLM_apply,
    PiLp.single_apply]

namespace SmoothCoordinateChart

theorem exists_elliptic_bounds_on_compact (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (region : Set SpatialPoint)
    (hcompact : IsCompact region) (hnonempty : region.Nonempty)
    (hregion : region ⊆ coordinateChart.chart.target) :
    ∃ ellipticity > 0, ∃ traceBound driftBound : ℝ,
      Elliptic.IsUniformlyElliptic
        (coordinatePrincipal (coordinateChart.metricInCoordinates data)) region ellipticity ∧
      (∀ point ∈ region, LinearMap.trace ℝ SpatialPoint
        (coordinatePrincipal (coordinateChart.metricInCoordinates data) point :
          SpatialPoint →ₗ[ℝ] SpatialPoint) ≤ traceBound) ∧
      ∀ point ∈ region,
        ‖coordinateLaplacianDrift (coordinateChart.metricInCoordinates data) point‖ ≤ driftBound := by
  obtain ⟨ellipticity, hpositive, helliptic⟩ :=
    coordinateChart.principal_uniformlyElliptic_on_compact data region hcompact hnonempty hregion
  have htrace : ContinuousOn (fun point => LinearMap.trace ℝ SpatialPoint
      (coordinatePrincipal (coordinateChart.metricInCoordinates data) point :
        SpatialPoint →ₗ[ℝ] SpatialPoint)) region := by
    simp_rw [trace_coordinatePrincipal]
    intro point hpoint
    have hinverse := contDiffAt_tensor_inverse
      (coordinateChart.metricInCoordinates_contDiffAt data (hregion hpoint))
      (coordinateChart.metricInCoordinates_posDef data (hregion hpoint)).det_pos.ne'
    exact (ContDiffAt.sum fun i _ =>
      (tensorEntryMap i i).contDiff.contDiffAt.comp point hinverse).continuousAt.continuousWithinAt
  have hdrift : ContinuousOn (fun point =>
      ‖coordinateLaplacianDrift (coordinateChart.metricInCoordinates data) point‖) region := by
    intro point hpoint
    exact (coordinateLaplacianDrift_contDiffAt
      (coordinateChart.metricInCoordinates_contDiffAt data (hregion hpoint))
      (coordinateChart.metricInCoordinates_posDef data (hregion hpoint)).det_pos.ne').continuousAt.norm.continuousWithinAt
  obtain ⟨traceBound, htraceBound⟩ := (hcompact.image_of_continuousOn htrace).bddAbove
  obtain ⟨driftBound, hdriftBound⟩ := (hcompact.image_of_continuousOn hdrift).bddAbove
  exact ⟨ellipticity, hpositive, traceBound, driftBound, helliptic,
    fun point hpoint => htraceBound ⟨point, hpoint, rfl⟩,
    fun point hpoint => hdriftBound ⟨point, hpoint, rfl⟩⟩

end SmoothCoordinateChart

end

end JSPPenrose
