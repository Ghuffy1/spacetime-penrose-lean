module

public import JSPPenrose.LaplacianFluxLimit

/-!
Comparison of the metric Laplacian flux with the ordinary radial flux.
For a scalar direction with inverse-radius decay, asymptotic flatness
makes the difference of their sphere integrals tend to zero.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

local instance : IsFiniteMeasure unitSphereArea := by
  unfold unitSphereArea
  infer_instance

theorem coordinateSphereIntegral_tendsto_zero_of_scaled_limit
    (function : SpatialPoint → ℝ)
    (hlimit : Tendsto (fun point => ‖point‖ ^ 2 * function point)
      (cocompact SpatialPoint) (𝓝 0)) :
    Tendsto (fun radius => coordinateSphereIntegral radius function) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro epsilon hepsilon
  have hsmall := hlimit.eventually (Metric.ball_mem_nhds 0
    (div_pos hepsilon (show 0 < 8 * Real.pi by positivity)))
  obtain ⟨compact, hcompact, houtside⟩ := mem_cocompact.mp hsmall
  obtain ⟨bound, hbound, hnorm⟩ := hcompact.isBounded.exists_pos_norm_le
  refine ⟨bound + 1, fun radius hradius => ?_⟩
  have hrpositive : 0 < radius := by linarith
  have hpoint (direction : SpatialUnitSphere) :
      ‖radius ^ 2 * function (radius • (direction : SpatialPoint))‖ ≤
        epsilon / (8 * Real.pi) := by
    have hscale : ‖radius • (direction : SpatialPoint)‖ = radius := by
      rw [norm_smul, Real.norm_of_nonneg hrpositive.le]
      simp
    have hnot : radius • (direction : SpatialPoint) ∉ compact := by
      intro hmem
      have := hnorm _ hmem
      rw [hscale] at this
      linarith
    have h := houtside hnot
    change dist (‖radius • (direction : SpatialPoint)‖ ^ 2 *
      function (radius • (direction : SpatialPoint))) 0 < epsilon / (8 * Real.pi) at h
    rw [hscale, dist_zero_right] at h
    exact h.le
  rw [dist_zero_right, coordinateSphereIntegral, ← integral_const_mul]
  have hintegral := norm_integral_le_of_norm_le_const (μ := unitSphereArea)
    (f := fun direction : SpatialUnitSphere =>
      radius ^ 2 * function (radius • (direction : SpatialPoint)))
    (Eventually.of_forall hpoint)
  rw [unitSphereArea_total_real] at hintegral
  have hconstant : epsilon / (8 * Real.pi) * (4 * Real.pi) = epsilon / 2 := by
    field_simp
    ring
  rw [hconstant] at hintegral
  exact hintegral.trans_lt (by linarith)

theorem laplacianFluxVector_sub_radialDerivative (metric : TensorField)
    (function : SpatialPoint → ℝ) (point : SpatialPoint) :
    radialContraction (laplacianFluxVector metric function) point - radialDerivative function point =
      ∑ i, ∑ j, (weightedInverseMetric metric point - 1) i j *
        partialDerivative j function point * (point i / ‖point‖) := by
  have hidentity :
      (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (1 : CovariantTensor) i j * partialDerivative j function point * (point i / ‖point‖)) =
      radialDerivative function point := by
    simp [Matrix.one_apply, radialDerivative]
  rw [← hidentity]
  simp only [radialContraction, laplacianFluxVector, Matrix.sub_apply,
    sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]

theorem norm_laplacianFluxVector_sub_radialDerivative_le (metric : TensorField)
    (function : SpatialPoint → ℝ) (point : SpatialPoint) (hpoint : 0 < ‖point‖) :
    ‖radialContraction (laplacianFluxVector metric function) point - radialDerivative function point‖ ≤
      9 * ‖weightedInverseMetric metric point - 1‖ * ‖fderiv ℝ function point‖ := by
  rw [laplacianFluxVector_sub_radialDerivative]
  calc
    _ ≤ ∑ _i : SpatialIndex, ∑ _j : SpatialIndex,
        ‖weightedInverseMetric metric point - 1‖ * ‖fderiv ℝ function point‖ := by
      apply norm_sum_le_of_le
      intro i _
      apply norm_sum_le_of_le
      intro j _
      rw [norm_mul, norm_mul]
      calc
        _ ≤ (‖weightedInverseMetric metric point - 1‖ * ‖fderiv ℝ function point‖) * 1 :=
          mul_le_mul (mul_le_mul (Matrix.norm_apply_le_norm _)
            (norm_partialDerivative_le function point j) (norm_nonneg _) (norm_nonneg _))
            (norm_radialCoordinate_le hpoint i) (norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    _ = _ := by simp [Finset.sum_const]; ring

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem weightedInverseMetric_tendsto_one (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    Tendsto (weightedInverseMetric (endChart.metricInCoordinates data))
      (cocompact SpatialPoint) (𝓝 1) := by
  have h := (endChart.volumeDensity_tendsto_one data hdecay).smul
    (endChart.inverseMetric_tendsto_one data hdecay)
  change Tendsto (fun point => Real.sqrt (endChart.metricInCoordinates data point).det •
    (endChart.metricInCoordinates data point)⁻¹) (cocompact SpatialPoint) (𝓝 1)
  simpa only [one_smul, volumeDensity] using h

theorem scaled_laplacianRadialFlux_difference_tendsto_zero (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (function : SpatialPoint → ℝ)
    (hdecay : endChart.HasRequiredDecay data) (hfunction : DerivativeDecay 1 1 function) :
    Tendsto (fun point => ‖point‖ ^ 2 *
        (radialContraction (laplacianFluxVector (endChart.metricInCoordinates data) function) point -
          radialDerivative function point)) (cocompact SpatialPoint) (𝓝 0) := by
  obtain ⟨constant, hconstant, radius, hradius, hbound⟩ := hfunction
  apply squeeze_zero_norm' (a := fun point =>
    (9 * constant) * ‖weightedInverseMetric (endChart.metricInCoordinates data) point - 1‖)
  · filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop radius] with point hpoint
    have hpositive : 0 < ‖point‖ := hradius.trans hpoint
    have hderivative : ‖fderiv ℝ function point‖ ≤ constant * ‖point‖ ^ (-2 : ℝ) := by
      simpa only [norm_iteratedFDeriv_one, Nat.cast_one, one_add_one_eq_two] using
        hbound 1 (by rfl) point hpoint
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ ‖point‖ ^ 2 *
          (9 * ‖weightedInverseMetric (endChart.metricInCoordinates data) point - 1‖ *
            (constant * ‖point‖ ^ (-2 : ℝ))) := by
        gcongr
        exact (norm_laplacianFluxVector_sub_radialDerivative_le _ _ _ hpositive).trans
          (mul_le_mul_of_nonneg_left hderivative (by positivity))
      _ = (9 * constant) * ‖weightedInverseMetric (endChart.metricInCoordinates data) point - 1‖ := by
        rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]
        field_simp
  · have h := ((endChart.weightedInverseMetric_tendsto_one data hdecay).sub_const 1).norm
    simpa only [sub_self, norm_zero, mul_zero] using h.const_mul (9 * constant)

theorem laplacianRadialFlux_difference_tendsto_zero (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hdecay : endChart.HasRequiredDecay data)
    (hfunction : DerivativeDecay 1 1 (function ∘ endChart.chart.symm)) :
    Tendsto (fun radius => endChart.laplacianFlux data function radius -
        coordinateSphereIntegral radius (radialDerivative (function ∘ endChart.chart.symm)))
      atTop (𝓝 0) := by
  have hlimit := coordinateSphereIntegral_tendsto_zero_of_scaled_limit _
    (endChart.scaled_laplacianRadialFlux_difference_tendsto_zero data _ hdecay hfunction)
  apply hlimit.congr'
  filter_upwards [eventually_gt_atTop endChart.radius] with radius hradius
  have hradial : ContinuousOn (radialDerivative (function ∘ endChart.chart.symm))
      {point : SpatialPoint | endChart.radius < ‖point‖} := by
    intro point hpoint
    have htarget : point ∈ endChart.chart.target := by
      simpa only [endChart.chart_target, mem_ofPred_eq] using hpoint
    exact (radialDerivative_continuousAt
      (endChart.scalarInCoordinates_contDiffAt function hsmooth htarget)
      (norm_pos_iff.mp (endChart.radius_pos.trans hpoint))).continuousWithinAt
  have hweighted : ContinuousOn (radialContraction
      (laplacianFluxVector (endChart.metricInCoordinates data) (function ∘ endChart.chart.symm)))
      {point : SpatialPoint | endChart.radius < ‖point‖} := by
    intro point hpoint
    have htarget : point ∈ endChart.chart.target := by
      simpa only [endChart.chart_target, mem_ofPred_eq] using hpoint
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_radialContraction _ (norm_pos_iff.mp (endChart.radius_pos.trans hpoint))
    intro index
    exact (continuous_apply index).continuousAt.comp
      (laplacianFluxVector_contDiffAt (endChart.metricInCoordinates_contDiffAt data htarget)
      (endChart.scalarInCoordinates_contDiffAt function hsmooth htarget)
      (endChart.metricInCoordinates_posDef data htarget).det_pos).continuousAt
  exact coordinateSphereIntegral_sub radius _ _
    (integrable_on_coordinateSphere hweighted (endChart.radius_pos.trans hradius) hradius)
    (integrable_on_coordinateSphere hradial (endChart.radius_pos.trans hradius) hradius)

variable [T2Space M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem exists_radialFlux_limit_of_integrable_laplacian (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hdecay : endChart.HasRequiredDecay data)
    (hfunction : DerivativeDecay 1 1 (function ∘ endChart.chart.symm))
    (hintegrable : Integrable (data.laplacian function) data.volume) :
    ∃ value : ℝ, Tendsto (fun radius => coordinateSphereIntegral radius
      (radialDerivative (function ∘ endChart.chart.symm))) atTop (𝓝 value) := by
  obtain ⟨value, hvalue⟩ := endChart.exists_laplacianFlux_limit_of_integrable
    data function hsmooth hdecay hintegrable
  have hdifference := endChart.laplacianRadialFlux_difference_tendsto_zero
    data function hsmooth hdecay hfunction
  refine ⟨value, ?_⟩
  simpa only [sub_zero, sub_sub_cancel] using hvalue.sub hdifference

end AsymptoticEnd

end

end JSPPenrose
