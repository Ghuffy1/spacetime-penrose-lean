module

public import JSPPenrose.LaplacianDivergence

/-!
The density-weighted normal flux has derivative equal to the integrated
metric Laplacian. Integrability of that source gives a finite flux limit.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def laplacianFlux (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (function : M → ℝ) (radius : ℝ) : ℝ :=
  coordinateSphereIntegral radius (radialContraction
    (laplacianFluxVector (endChart.metricInCoordinates data) (function ∘ endChart.chart.symm)))

theorem coordinateSphereIntegral_laplacianDivergence (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) {radius : ℝ}
    (hradius : endChart.radius < radius) :
    coordinateSphereIntegral radius (spatialDivergence
        (laplacianFluxVector (endChart.metricInCoordinates data) (function ∘ endChart.chart.symm))) =
      coordinateSphereIntegral radius (fun point =>
        endChart.volumeDensity data point * data.laplacian function (endChart.chart.symm point)) := by
  unfold coordinateSphereIntegral
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro unit
  apply endChart.laplacianFlux_divergence data function hsmooth
  rw [endChart.chart_target]
  simpa only [mem_ofPred_eq, norm_coordinateSpherePoint (endChart.radius_pos.trans hradius).le] using hradius

theorem hasDerivAt_laplacianFlux (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {radius : ℝ} (hradius : endChart.radius < radius) :
    HasDerivAt (endChart.laplacianFlux data function)
      (coordinateSphereIntegral radius (fun point =>
        endChart.volumeDensity data point * data.laplacian function (endChart.chart.symm point))) radius := by
  have hfield (point : SpatialPoint) (hpoint : endChart.radius < ‖point‖) :
      ContDiffAt ℝ ∞ (laplacianFluxVector (endChart.metricInCoordinates data)
        (function ∘ endChart.chart.symm)) point := by
    have htarget : point ∈ endChart.chart.target := by simpa only [endChart.chart_target, mem_ofPred_eq] using hpoint
    exact laplacianFluxVector_contDiffAt (endChart.metricInCoordinates_contDiffAt data htarget)
      (endChart.scalarInCoordinates_contDiffAt function hsmooth htarget)
      (endChart.metricInCoordinates_posDef data htarget).det_pos
  have h := hasDerivAt_coordinateFlux endChart.radius_pos hfield hradius
  rw [endChart.coordinateSphereIntegral_laplacianDivergence data function hsmooth hradius] at h
  exact h

theorem laplacianFlux_sub_eq_integral (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {lower upper : ℝ} (hlower : endChart.radius < lower) (horder : lower ≤ upper) :
    endChart.laplacianFlux data function upper - endChart.laplacianFlux data function lower =
      ∫ radius in lower..upper, coordinateSphereIntegral radius (fun point =>
        endChart.volumeDensity data point * data.laplacian function (endChart.chart.symm point)) := by
  have hfield (point : SpatialPoint) (hpoint : endChart.radius < ‖point‖) :
      ContDiffAt ℝ ∞ (laplacianFluxVector (endChart.metricInCoordinates data)
        (function ∘ endChart.chart.symm)) point := by
    have htarget : point ∈ endChart.chart.target := by simpa only [endChart.chart_target, mem_ofPred_eq] using hpoint
    exact laplacianFluxVector_contDiffAt (endChart.metricInCoordinates_contDiffAt data htarget)
      (endChart.scalarInCoordinates_contDiffAt function hsmooth htarget)
      (endChart.metricInCoordinates_posDef data htarget).det_pos
  rw [laplacianFlux, laplacianFlux,
    coordinateFlux_sub_eq_intervalIntegral_divergence endChart.radius_pos hfield hlower horder]
  apply intervalIntegral.integral_congr
  intro radius hradius
  rw [uIcc_of_le horder] at hradius
  exact endChart.coordinateSphereIntegral_laplacianDivergence data function hsmooth (hlower.trans_le hradius.1)

theorem exists_laplacianFlux_limit (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {radius : ℝ} (hradius : 0 < radius) (hrend : endChart.radius ≤ radius)
    (hintegrable : IntegrableOn (fun point => endChart.volumeDensity data point *
        data.laplacian function (endChart.chart.symm point)) {point : SpatialPoint | radius < ‖point‖}) :
    ∃ value : ℝ, Tendsto (endChart.laplacianFlux data function) atTop (𝓝 value) := by
  have htarget (point : SpatialPoint) (hpoint : radius < ‖point‖) : point ∈ endChart.chart.target := by
    simpa only [endChart.chart_target, mem_ofPred_eq] using hrend.trans_lt hpoint
  have hfield (point : SpatialPoint) (hpoint : radius < ‖point‖) :
      ContDiffAt ℝ ∞ (laplacianFluxVector (endChart.metricInCoordinates data)
        (function ∘ endChart.chart.symm)) point :=
    laplacianFluxVector_contDiffAt (endChart.metricInCoordinates_contDiffAt data (htarget point hpoint))
      (endChart.scalarInCoordinates_contDiffAt function hsmooth (htarget point hpoint))
      (endChart.metricInCoordinates_posDef data (htarget point hpoint)).det_pos
  have hdivergence : IntegrableOn (spatialDivergence
      (laplacianFluxVector (endChart.metricInCoordinates data) (function ∘ endChart.chart.symm)))
      {point : SpatialPoint | radius < ‖point‖} := by
    apply hintegrable.congr
    apply ae_restrict_of_forall_mem (isOpen_lt continuous_const continuous_norm).measurableSet
    intro point hpoint
    exact (endChart.laplacianFlux_divergence data function hsmooth (htarget point hpoint)).symm
  exact exists_coordinateFlux_limit hradius hfield hdivergence

variable [T2Space M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem exists_radius_laplacianSource_integrable (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hdecay : endChart.HasRequiredDecay data) (hintegrable : Integrable (data.laplacian function) data.volume) :
    ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      IntegrableOn (fun point => endChart.volumeDensity data point *
        data.laplacian function (endChart.chart.symm point)) {point : SpatialPoint | radius < ‖point‖} := by
  obtain ⟨integralRadius, _, hequivalence⟩ := endChart.exists_radius_integrableOn_iff data hdecay (F := ℝ)
  obtain ⟨densityRadius, _, hdensity⟩ := endChart.exists_radius_volumeDensity_bounds data hdecay
  let radius := max endChart.radius (max integralRadius densityRadius)
  have hrend : endChart.radius ≤ radius := le_max_left _ _
  have hrintegral : integralRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hrdensity : densityRadius ≤ radius := (le_max_right _ _).trans (le_max_right _ _)
  have hcontinuous : Continuous (data.laplacian function) :=
    (show ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.laplacian function) from
      fun point => data.laplacian_smoothAt (hsmooth.contMDiffAt (x := point))).continuous
  have hcoordinate := endChart.integrable_comp_inverseChart data hcontinuous hintegrable
  have hunweighted : IntegrableOn (fun point => data.laplacian function (endChart.chart.symm point))
      {point : SpatialPoint | radius < ‖point‖} :=
    ((hequivalence (data.laplacian function ∘ endChart.chart.symm)).mp hcoordinate.integrableOn).mono_set
      (fun point hpoint => hrintegral.trans_lt hpoint)
  have htarget : {point : SpatialPoint | radius < ‖point‖} ⊆ endChart.chart.target := by
    intro point hpoint
    simpa only [endChart.chart_target, mem_ofPred_eq] using hrend.trans_lt hpoint
  have hweightedContinuous : ContinuousOn (fun point => endChart.volumeDensity data point *
      data.laplacian function (endChart.chart.symm point)) {point : SpatialPoint | radius < ‖point‖} :=
    ((endChart.volumeDensity_continuousOn data).mul
      (hcontinuous.comp_continuousOn endChart.chart.symm.continuousOn)).mono htarget
  refine ⟨radius, endChart.radius_pos.trans_le hrend, hrend, ?_⟩
  apply (hunweighted.norm.const_mul 2).mono'
    (hweightedContinuous.aestronglyMeasurable (isOpen_lt continuous_const continuous_norm).measurableSet)
  apply ae_restrict_of_forall_mem (isOpen_lt continuous_const continuous_norm).measurableSet
  intro point hpoint
  rw [norm_mul, Real.norm_of_nonneg (endChart.volumeDensity_nonneg data point)]
  exact mul_le_mul_of_nonneg_right (hdensity point (hrdensity.trans_lt hpoint)).2 (norm_nonneg _)

theorem exists_laplacianFlux_limit_of_integrable (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hdecay : endChart.HasRequiredDecay data) (hintegrable : Integrable (data.laplacian function) data.volume) :
    ∃ value : ℝ, Tendsto (endChart.laplacianFlux data function) atTop (𝓝 value) := by
  obtain ⟨radius, hradius, hrend, hsource⟩ :=
    endChart.exists_radius_laplacianSource_integrable data function hsmooth hdecay hintegrable
  exact endChart.exists_laplacianFlux_limit data function hsmooth hradius hrend hsource

end

end JSPPenrose.AsymptoticEnd
