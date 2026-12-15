module

public import JSPPenrose.NonlinearEvansLocalization
public import JSPPenrose.CoordinateJangFluxL2
public import JSPPenrose.LocalCoordinateJangFlux

/-!
Actual L2 coordinate flux classes for an arbitrary H1 graph and the
smooth inverse metric. Smooth-test integral identities extend to H01
without requiring a boundary condition on the graph.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_coordinate_viscous_flux
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall center radius ⊆ chart.chart.target) (viscosity : ℝ)
    (graph : H1amb (ball center radius)) :
    ∃ components : Fin 3 → L2D (ball center radius),
      vectorOfClasses components =ᵐ[volume.restrict (ball center radius)]
        fun point => chart.jangCoordinateFlux data viscosity point
          (vectorOfClasses (fun index => graph index.succ) point) := by
  let region := ball center radius
  let compact := closedBall center radius
  let coefficient := coordinatePrincipal (chart.metricInCoordinates data)
  let density := chart.volumeDensity data
  have hregion : MeasurableSet region := isOpen_ball.measurableSet
  have hcompact : IsCompact compact := isCompact_closedBall _ _
  have hnonempty : compact.Nonempty := ⟨center, mem_closedBall_self hradius.le⟩
  have hcoefficient : ContinuousOn coefficient compact := fun point hpoint =>
    (chart.inverseMetric_contDiffAt data (htarget hpoint)).continuousAt.continuousWithinAt
  have hdensity : ContinuousOn density compact :=
    (chart.volumeDensity_continuousOn data).mono htarget
  obtain ⟨metricEllipticity, hmetricEllipticity, hcoercive⟩ :=
    chart.principal_uniformlyElliptic_on_compact data compact hcompact hnonempty htarget
  obtain ⟨rawCoefficient, hcoefficientBound⟩ := hcompact.exists_bound_of_continuousOn hcoefficient
  obtain ⟨rawDensity, hdensityBound⟩ := hcompact.exists_bound_of_continuousOn hdensity
  let coefficientBound := max rawCoefficient 0
  let densityBound := max rawDensity 0
  have hcoefficientNorm : ∀ᵐ point ∂volume.restrict region, ‖coefficient point‖ ≤ coefficientBound := by
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    exact (hcoefficientBound point (ball_subset_closedBall hpoint)).trans (le_max_left _ _)
  have hdensityNorm : ∀ᵐ point ∂volume.restrict region, |density point| ≤ densityBound := by
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    have raw : |density point| ≤ rawDensity := by
      simpa only [Real.norm_eq_abs] using hdensityBound point (ball_subset_closedBall hpoint)
    exact raw.trans (le_max_left _ _)
  have hpositive : ∀ᵐ point ∂volume.restrict region, ∀ vector : SpatialPoint,
      0 ≤ inner ℝ (coefficient point vector) vector := by
    filter_upwards [ae_restrict_mem hregion] with point hpoint vector
    exact (mul_nonneg hmetricEllipticity.le (sq_nonneg _)).trans
      (hcoercive.coercive point (ball_subset_closedBall hpoint) vector)
  let vectorFlux := Jang.weightedViscousFluxL2 coefficient
    ((hcoefficient.mono ball_subset_closedBall).aestronglyMeasurable hregion)
    density ((hdensity.mono ball_subset_closedBall).aestronglyMeasurable hregion)
    coefficientBound densityBound (le_max_right _ _) (le_max_right _ _)
    hcoefficientNorm hdensityNorm hpositive viscosity
    (vectorOfClasses (fun index => graph index.succ))
  let components := EllipticPdes.H1Graph.lpPiLpEquiv (volume.restrict region) vectorFlux
  have hvector : vectorOfClasses components = vectorFlux :=
    (EllipticPdes.H1Graph.lpPiLpEquiv (volume.restrict region)).symm_apply_apply vectorFlux
  refine ⟨components, ?_⟩
  rw [hvector]
  exact Jang.weightedViscousFluxL2_ae coefficient
    ((hcoefficient.mono ball_subset_closedBall).aestronglyMeasurable hregion)
    density ((hdensity.mono ball_subset_closedBall).aestronglyMeasurable hregion)
    coefficientBound densityBound (le_max_right _ _) (le_max_right _ _)
    hcoefficientNorm hdensityNorm hpositive viscosity _

theorem coordinate_flux_weak_form
    {region : Set SpatialPoint} (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (viscosity : ℝ) (graph : H1amb region) (forcing : L2D region)
    (components : Fin 3 → L2D region)
    (hcomponents : vectorOfClasses components =ᵐ[volume.restrict region]
      fun point => chart.jangCoordinateFlux data viscosity point
        (vectorOfClasses (fun index => graph index.succ) point))
    (hequation : ∀ test : SpatialPoint → ℝ, IsTestFn region test →
      (∫ point in region, inner ℝ (chart.jangCoordinateFlux data viscosity point
        (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point)) =
        ∫ point in region, forcing point * test point) :
    ∀ test : H01 region,
      (∑ index, inner ℝ (components index) ((test : H1amb region) index.succ)) =
        inner ℝ forcing ((test : H1amb region) 0) := by
  apply weak_form_of_test_functions
  intro test htest
  have hgradient : vectorOfClasses (fun index => htest.testGraph index.succ) =ᵐ[volume.restrict region]
      gradient test := by
    filter_upwards [vectorOfClasses_ae (fun index => htest.testGraph index.succ),
      ae_all_iff.mpr (fun index => htest.coeFn_partialCls index)] with point hvector hpartials
    rw [hvector]
    ext index
    change htest.testGraph index.succ point = _
    rw [IsTestFn.testGraph_succ, hpartials index]
    simpa only [partialD, EuclideanSpace.inner_single_left, map_one, one_mul] using
      (EllipticPdes.inner_gradient_right test point (EuclideanSpace.single index 1)).symm
  rw [← vectorOfClasses_inner components (fun index => htest.testGraph index.succ),
    L2.inner_def, L2.real_inner_eq_integral]
  calc
    _ = ∫ point in region, inner ℝ (chart.jangCoordinateFlux data viscosity point
        (vectorOfClasses (fun index => graph index.succ) point)) (gradient test point) := by
      apply integral_congr_ae
      filter_upwards [hcomponents, hgradient] with point hflux hgrad
      rw [hflux, hgrad]
    _ = ∫ point in region, forcing point * test point := hequation test htest
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [htest.coeFn_testCls] with point hpoint
      rw [IsTestFn.testGraph_zero, hpoint]

end

end JSPPenrose.SmoothCoordinateChart
