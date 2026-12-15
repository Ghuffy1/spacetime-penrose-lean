module

public import JSPPenrose.LocalCoordinateJangFlux
public import JSPPenrose.NonlinearFluxDifference
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
The actual coordinate flux has a jointly Borel measurable extension
from a compact coordinate ball. Its monotonicity, vector Lipschitz
bound and spatial commutator estimate are inherited on that ball.
-/

@[expose] public section

namespace JSPPenrose.Jang

noncomputable section

open MeasureTheory
open scoped Topology RealInnerProductSpace

theorem measurable_weightedViscousCoefficientFlux
    {X : Type*} [MeasurableSpace X]
    {coefficient : X → SpatialPoint →L[ℝ] SpatialPoint}
    (hcoefficient : Measurable coefficient) {density : X → ℝ} (hdensity : Measurable density)
    (viscosity : ℝ) :
    Measurable (fun pair : X × SpatialPoint =>
      weightedViscousCoefficientFlux (density pair.1) (coefficient pair.1) viscosity pair.2) := by
  have hevaluation : Continuous (fun pair : (SpatialPoint →L[ℝ] SpatialPoint) × SpatialPoint =>
      pair.1 pair.2) := continuous_fst.clm_apply continuous_snd
  have hproduct : Measurable (fun pair : X × SpatialPoint => coefficient pair.1 pair.2) :=
    hevaluation.measurable.comp ((hcoefficient.comp measurable_fst).prodMk measurable_snd)
  have hweight : Measurable (fun pair : X × SpatialPoint =>
      coefficientWeight (coefficient pair.1) pair.2) :=
    (measurable_const.add (hproduct.inner measurable_snd)).sqrt
  exact (hdensity.comp measurable_fst).smul
    ((hweight.inv.smul hproduct).add (hproduct.const_smul viscosity))

end

end JSPPenrose.Jang

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_measurable_jang_flux_bounds
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall center radius ⊆ chart.chart.target)
    (viscosity : ℝ) (hviscosity : 0 < viscosity) :
    ∃ flux : SpatialPoint → SpatialPoint → SpatialPoint,
      Measurable (Function.uncurry flux) ∧
      (∀ point ∈ closedBall center radius, ∀ vector,
        flux point vector = chart.jangCoordinateFlux data viscosity point vector) ∧
      ∃ ellipticity > (0 : ℝ), ∃ bound ≥ (0 : ℝ), ellipticity ≤ bound ∧
        ∃ spatialBound ≥ (0 : ℝ),
          (∀ point ∈ closedBall center radius, ∀ first second,
            ellipticity * ‖first - second‖ ^ 2 ≤
              inner ℝ (flux point first - flux point second) (first - second)) ∧
          (∀ point ∈ closedBall center radius, ∀ first second,
            ‖flux point first - flux point second‖ ≤ bound * ‖first - second‖) ∧
          (∀ first ∈ closedBall center radius, ∀ second ∈ closedBall center radius,
            ∀ vector, ‖flux first vector - flux second vector‖ ≤
              spatialBound * ‖first - second‖ * ‖vector‖) := by
  classical
  let compact := closedBall center radius
  let coefficient := coordinatePrincipal (chart.metricInCoordinates data)
  let density := chart.volumeDensity data
  let coefficientExtension : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint :=
    compact.piecewise coefficient (fun _ => 0)
  let densityExtension : SpatialPoint → ℝ := compact.piecewise density (fun _ => 0)
  have hcoefficient : Measurable coefficientExtension :=
    (show ContinuousOn coefficient compact from fun point hpoint =>
      (chart.inverseMetric_contDiffAt data (htarget hpoint)).continuousAt.continuousWithinAt).measurable_piecewise continuousOn_const isClosed_closedBall.measurableSet
  have hdensity : Measurable densityExtension :=
    (chart.volumeDensity_continuousOn data |>.mono htarget).measurable_piecewise continuousOn_const isClosed_closedBall.measurableSet
  let flux := fun point vector => Jang.weightedViscousCoefficientFlux
    (densityExtension point) (coefficientExtension point) viscosity vector
  have hflux : Measurable (Function.uncurry flux) :=
    Jang.measurable_weightedViscousCoefficientFlux hcoefficient hdensity viscosity
  have hagree (point : SpatialPoint) (hpoint : point ∈ compact) (vector : SpatialPoint) :
      flux point vector = chart.jangCoordinateFlux data viscosity point vector := by
    simp only [flux, densityExtension, coefficientExtension,
      piecewise_eq_of_mem compact density (fun _ => 0) hpoint,
      piecewise_eq_of_mem compact coefficient (fun _ => 0) hpoint, jangCoordinateFlux, density, coefficient]
  obtain ⟨metricEllipticity, hmetricEllipticity, densityLower, hdensityLower,
    spatialBound, hspatialBound, hmonotone, hspatial⟩ :=
    chart.exists_jangCoordinateFlux_bounds data center radius hradius htarget viscosity hviscosity.le
  obtain ⟨rawBound, hrawBound, hlipschitz⟩ :=
    chart.exists_jangCoordinateFlux_vector_lipschitz data center radius hradius htarget viscosity
  let ellipticity := densityLower * viscosity * metricEllipticity
  let bound := max rawBound ellipticity
  have hellipticity : 0 < ellipticity := mul_pos (mul_pos hdensityLower hviscosity) hmetricEllipticity
  refine ⟨flux, hflux, hagree, ellipticity, hellipticity, bound,
    hrawBound.trans (le_max_left _ _), le_max_right _ _, spatialBound, hspatialBound, ?_, ?_, ?_⟩
  · intro point hpoint first second
    rw [hagree point hpoint first, hagree point hpoint second]
    exact hmonotone point hpoint first second
  · intro point hpoint first second
    rw [hagree point hpoint first, hagree point hpoint second]
    exact (hlipschitz point hpoint first second).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro first hfirst second hsecond vector
    rw [hagree first hfirst vector, hagree second hsecond vector]
    exact hspatial first hfirst second hsecond vector

end

end JSPPenrose.SmoothCoordinateChart
