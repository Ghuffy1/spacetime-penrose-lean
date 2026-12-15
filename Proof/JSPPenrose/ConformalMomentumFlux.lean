module

public import JSPPenrose.SphereDecay

/-!
The conformal momentum-flux integrand scales by the square of the
factor. Quantitative bounds retain the original coordinate-sphere flux.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

theorem norm_momentumFluxIntegrand_le (metric tensor : TensorField) (point : SpatialPoint)
    (hpoint : 0 < ‖point‖) (hmetric : ‖metric point‖ ≤ 2) (hinverse : ‖(metric point)⁻¹‖ ≤ 2)
    (index : SpatialIndex) :
    ‖momentumFluxIntegrand metric tensor index point‖ ≤ 111 * ‖tensor point‖ := by
  have htrace : ‖tensorTrace metric tensor point‖ ≤ 18 * ‖tensor point‖ := by
    apply (norm_tensorTrace_le metric tensor point).trans
    nlinarith [norm_nonneg (tensor point)]
  unfold momentumFluxIntegrand
  calc
    _ ≤ ∑ _j : SpatialIndex, 37 * ‖tensor point‖ := by
      apply norm_sum_le_of_le
      intro j _
      rw [norm_mul]
      have hentry : ‖tensor point index j - tensorTrace metric tensor point * metric point index j‖ ≤
          37 * ‖tensor point‖ := by
        apply (norm_sub_le _ _).trans
        rw [norm_mul]
        have hmetricEntry : ‖metric point index j‖ ≤ 2 := (Matrix.norm_apply_le_norm _).trans hmetric
        have hproduct := mul_le_mul htrace hmetricEntry (norm_nonneg _)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18) (norm_nonneg (tensor point)))
        nlinarith [Matrix.norm_apply_le_norm (tensor point) (i := index) (j := j)]
      calc
        _ ≤ (37 * ‖tensor point‖) * 1 := mul_le_mul hentry (norm_radialCoordinate_le hpoint j)
          (norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    _ = _ := by simp [Finset.sum_const]; ring

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem conformal_tensorTrace_inCoordinates (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) {point : SpatialPoint} (hpoint : point ∈ endChart.chart.target) :
    tensorTrace (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive))
        (endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive)) point =
      (factor (endChart.chart.symm point) ^ 2)⁻¹ *
        tensorTrace (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) point := by
  have hnew := endChart.intrinsicTrace_eq_coordinates (data.conformal factor hsmooth hpositive)
    (data.conformal factor hsmooth hpositive).secondFundamentalForm hpoint
  have hold := endChart.intrinsicTrace_eq_coordinates data data.secondFundamentalForm hpoint
  simp only [tensorComponents_secondFundamentalForm] at hnew hold
  rw [← hnew, ← hold]
  exact data.conformal_trace_secondFundamentalForm factor hsmooth hpositive (endChart.chart.symm point)

theorem conformal_momentumFluxIntegrand (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) {point : SpatialPoint} (hpoint : point ∈ endChart.chart.target)
    (index : SpatialIndex) :
    momentumFluxIntegrand (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive))
        (endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive)) index point =
      factor (endChart.chart.symm point) ^ 2 *
        momentumFluxIntegrand (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) index point := by
  have hentry (j : SpatialIndex) :
      endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive) point index j -
          tensorTrace (endChart.metricInCoordinates (data.conformal factor hsmooth hpositive))
              (endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive)) point *
            endChart.metricInCoordinates (data.conformal factor hsmooth hpositive) point index j =
        factor (endChart.chart.symm point) ^ 2 *
          (endChart.tensorInCoordinates data point index j -
            tensorTrace (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) point *
              endChart.metricInCoordinates data point index j) := by
    rw [endChart.conformal_tensorTrace_inCoordinates data factor hsmooth hpositive hpoint]
    simp only [conformal_tensorInCoordinates, conformal_metricInCoordinates, Matrix.smul_apply, smul_eq_mul]
    field_simp [(hpositive (endChart.chart.symm point)).ne']
  unfold momentumFluxIntegrand
  simp_rw [hentry, mul_assoc]
  rw [Finset.mul_sum]

theorem momentumFluxIntegrand_continuousOn (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (index : SpatialIndex) :
    ContinuousOn (momentumFluxIntegrand (endChart.metricInCoordinates data)
      (endChart.tensorInCoordinates data) index) endChart.chart.target := by
  intro point hpoint
  have hmetric := endChart.metricInCoordinates_contDiffAt data hpoint
  have htensor := endChart.tensorInCoordinates_contDiffAt data hpoint
  have htrace := (contDiffAt_tensorTrace hmetric htensor
    (endChart.metricInCoordinates_posDef data hpoint).det_pos.ne').continuousAt
  have hnorm : 0 < ‖point‖ := endChart.radius_pos.trans (by simpa [endChart.chart_target] using hpoint)
  have hentry (i j : SpatialIndex) :
      ContinuousAt (fun x => endChart.tensorInCoordinates data x i j -
        tensorTrace (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) x *
          endChart.metricInCoordinates data x i j) point :=
    ((tensorEntryMap i j).continuous.continuousAt.comp htensor.continuousAt).sub
      (htrace.mul ((tensorEntryMap i j).continuous.continuousAt.comp hmetric.continuousAt))
  exact (continuousAt_radialContraction (fun j => hentry index j) (norm_pos_iff.mp hnorm)).continuousWithinAt

end AsymptoticEnd

end

end JSPPenrose
