module

public import JSPPenrose.QuadraticCoordinateGeometry
public import JSPPenrose.LevelSetMeanCurvature

/-!
The quadratic coordinate level sets have positive signed null expansions
on a sufficiently far asymptotically flat tail. The curvature and tensor
bounds are obtained from the original metric and second fundamental form.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold Matrix Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem quadraticCoordinateRadius_laplacian_error_le (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hmetric : ∀ vector : SpatialPoint,
      (1 / 2 : ℝ) * ‖vector‖ ^ 2 ≤
        ⟪vector, Elliptic.matrixCLM (chart.metricInCoordinates data point) vector⟫) :
    |data.laplacian chart.quadraticCoordinateRadius (chart.chart.symm point) - 3| ≤
      54 * ‖coordinateHessian (chart.metricInCoordinates data) quadraticRadius point -
        chart.metricInCoordinates data point‖ := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent (chart.chart.symm point))
  have hdimension : Module.finrank ℝ (SpatialTangent (chart.chart.symm point)) = 3 := by
    change Module.finrank ℝ SpatialPoint = 3
    simp [SpatialPoint]
  have hcard : (∑ _index : Fin (Module.finrank ℝ (SpatialTangent (chart.chart.symm point))), (1 : ℝ)) = 3 := by
    simp [hdimension]
  have hequal : data.laplacian chart.quadraticCoordinateRadius (chart.chart.symm point) - 3 =
      ∑ index, (data.hessianTensor chart.quadraticCoordinateRadius (chart.chart.symm point)
        (basis index) (basis index) - 1) := by
    rw [data.laplacian_eq_sum _ _ basis, Finset.sum_sub_distrib, hcard]
  rw [hequal, ← Real.norm_eq_abs]
  calc
    _ ≤ ∑ _index : Fin (Module.finrank ℝ (SpatialTangent (chart.chart.symm point))),
        18 * ‖coordinateHessian (chart.metricInCoordinates data) quadraticRadius point -
          chart.metricInCoordinates data point‖ := by
      apply norm_sum_le_of_le
      intro index _
      exact chart.norm_quadraticCoordinateRadius_hessian_error_unit_le data hpoint hmetric
        (basis index) (basis.inner_eq_one index)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdimension, nsmul_eq_mul]; ring

theorem tangentialTrace_tensor_bound (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hmetric : ∀ vector : SpatialPoint,
      (1 / 2 : ℝ) * ‖vector‖ ^ 2 ≤
        ⟪vector, Elliptic.matrixCLM (chart.metricInCoordinates data point) vector⟫)
    (vector : SpatialTangent (chart.chart.symm point))
    (hunit : data.metric.inner (chart.chart.symm point) vector vector = 1)
    (hinverse : ‖(chart.metricInCoordinates data point)⁻¹‖ ≤ 2) :
    |data.intrinsicTrace data.secondFundamentalForm (chart.chart.symm point) -
      data.secondFundamentalForm (chart.chart.symm point) vector vector| ≤
        36 * ‖chart.tensorInCoordinates data point‖ := by
  have htrace : |data.intrinsicTrace data.secondFundamentalForm (chart.chart.symm point)| ≤
      18 * ‖chart.tensorInCoordinates data point‖ := by
    rw [chart.intrinsicTrace_eq_coordinates data data.secondFundamentalForm hpoint,
      chart.tensorComponents_secondFundamentalForm, ← Real.norm_eq_abs]
    apply (norm_tensorTrace_le _ _ point).trans
    have hfactor : 9 * ‖(chart.metricInCoordinates data point)⁻¹‖ ≤ (18 : ℝ) := by
      nlinarith only [hinverse]
    exact mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)
  have hnormal : |data.secondFundamentalForm (chart.chart.symm point) vector vector| ≤
      18 * ‖chart.tensorInCoordinates data point‖ := by
    simpa only [chart.tensorComponents_secondFundamentalForm, Real.norm_eq_abs] using
      chart.norm_tensor_unit_pairing_le data data.secondFundamentalForm hpoint hmetric vector hunit
  exact (abs_sub _ _).trans (by linarith)

theorem quadratic_level_meanCurvature_lower_bound
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M) (surface : EmbeddedSurface M S)
    {coordinate : SpatialPoint} (hcoordinate : coordinate ∈ chart.chart.target)
    (hnonzero : coordinate ≠ 0) (point : S) (hpoint : surface.map point = chart.chart.symm coordinate)
    (hmetric : ∀ vector : SpatialPoint,
      (1 / 2 : ℝ) * ‖vector‖ ^ 2 ≤
        ⟪vector, Elliptic.matrixCLM (chart.metricInCoordinates data coordinate) vector⟫)
    (herror : ‖coordinateHessian (chart.metricInCoordinates data) quadraticRadius coordinate -
      chart.metricInCoordinates data coordinate‖ ≤ 1 / 144) :
    (1 / 2 : ℝ) / ‖coordinate‖ ≤
      surface.meanCurvature data (data.unitGradient chart.quadraticCoordinateRadius) point := by
  have hregular := chart.quadraticCoordinateRadius_regular hcoordinate hnonzero
  have hsmooth := chart.quadraticCoordinateRadius_smoothAt (chart.chart.map_target hcoordinate)
  have hunit := data.unitGradient_unit hregular
  have hlaplacian := chart.quadraticCoordinateRadius_laplacian_error_le data hcoordinate hmetric
  have hnormal := chart.norm_quadraticCoordinateRadius_hessian_error_unit_le data hcoordinate hmetric
    (data.unitGradient chart.quadraticCoordinateRadius (chart.chart.symm coordinate)) hunit
  have hnumerator : 1 ≤ data.laplacian chart.quadraticCoordinateRadius (chart.chart.symm coordinate) -
      data.hessianTensor chart.quadraticCoordinateRadius (chart.chart.symm coordinate)
        (data.unitGradient chart.quadraticCoordinateRadius (chart.chart.symm coordinate))
        (data.unitGradient chart.quadraticCoordinateRadius (chart.chart.symm coordinate)) := by
    nlinarith [(abs_le.mp hlaplacian).1, (abs_le.mp hnormal).2]
  have hmagnitude := data.gradient_norm_pos hregular
  have hmagnitudeBound := chart.quadraticCoordinateRadius_gradient_norm_le data hcoordinate hmetric
  have hnorm := norm_pos_iff.mpr hnonzero
  rw [surface.meanCurvature_unitGradient data point (by simpa only [hpoint] using hsmooth)
    (by rw [hpoint]; simpa +instances using! hregular), hpoint]
  calc
    (1 / 2 : ℝ) / ‖coordinate‖ = 1 / (2 * ‖coordinate‖) := by ring
    _ ≤ 1 / data.tangentNorm (chart.chart.symm coordinate)
        (data.gradient chart.quadraticCoordinateRadius (chart.chart.symm coordinate)) :=
      one_div_le_one_div_of_le hmagnitude hmagnitudeBound
    _ ≤ _ := div_le_div_of_nonneg_right hnumerator hmagnitude.le

theorem quadratic_level_nullExpansion_pos
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M) (surface : EmbeddedSurface M S)
    {coordinate : SpatialPoint} (hcoordinate : coordinate ∈ chart.chart.target)
    (hnonzero : coordinate ≠ 0) (point : S) (hpoint : surface.map point = chart.chart.symm coordinate)
    (hmetric : ∀ vector : SpatialPoint,
      (1 / 2 : ℝ) * ‖vector‖ ^ 2 ≤
        ⟪vector, Elliptic.matrixCLM (chart.metricInCoordinates data coordinate) vector⟫)
    (herror : ‖coordinateHessian (chart.metricInCoordinates data) quadraticRadius coordinate -
      chart.metricInCoordinates data coordinate‖ ≤ 1 / 144)
    (hinverse : ‖(chart.metricInCoordinates data coordinate)⁻¹‖ ≤ 2)
    (htensor : ‖coordinate‖ * ‖chart.tensorInCoordinates data coordinate‖ < 1 / 144)
    (sign : HorizonSign) :
    0 < surface.nullExpansion data sign (data.unitGradient chart.quadraticCoordinateRadius) point := by
  have hmean := chart.quadratic_level_meanCurvature_lower_bound data surface hcoordinate hnonzero
    point hpoint hmetric herror
  have hregular := chart.quadraticCoordinateRadius_regular hcoordinate hnonzero
  have htrace := chart.tangentialTrace_tensor_bound data hcoordinate hmetric
    (data.unitGradient chart.quadraticCoordinateRadius (chart.chart.symm coordinate))
    (data.unitGradient_unit hregular) hinverse
  have hnorm := norm_pos_iff.mpr hnonzero
  have hsmall : 36 * ‖chart.tensorInCoordinates data coordinate‖ < (1 / 4 : ℝ) / ‖coordinate‖ := by
    apply (lt_div_iff₀ hnorm).mpr
    nlinarith
  rw [surface.nullExpansion_eq, hpoint]
  have hpositive : (0 : ℝ) < (1 / 2 : ℝ) / ‖coordinate‖ - (1 / 4 : ℝ) / ‖coordinate‖ :=
    sub_pos.mpr ((div_lt_div_iff_of_pos_right hnorm).mpr (by norm_num))
  cases sign <;> simp only [HorizonSign.factor, one_mul, neg_one_mul] <;>
    linarith [(abs_le.mp htrace).1, (abs_le.mp htrace).2]

end

end JSPPenrose.SmoothCoordinateChart

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_positive_quadratic_level_expansions (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      ∀ (S : Type*) [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S],
        ∀ (surface : EmbeddedSurface M S) (point : S) (coordinate : SpatialPoint),
          radius < ‖coordinate‖ → surface.map point = endChart.chart.symm coordinate →
          ∀ sign : HorizonSign,
            0 < surface.nullExpansion data sign
              (data.unitGradient endChart.toSmoothCoordinateChart.quadraticCoordinateRadius) point := by
  obtain ⟨metricRadius, hmetricRadius, hmetricEnd, hmetric⟩ :=
    endChart.exists_tail_metric_lower_bound data hdecay
  obtain ⟨inverseRadius, hinverseRadius, hinverse⟩ :=
    endChart.exists_radius_inverseMetric_bound data hdecay
  obtain ⟨herrorLimit, htensorLimit⟩ :=
    endChart.quadraticRadiusHessian_sub_metric_and_radius_tensor_tendsto_zero data hdecay
  have heventually := (herrorLimit.eventually_lt_const (show (0 : ℝ) < 1 / 144 by norm_num)).and
    (htensorLimit.eventually_lt_const (show (0 : ℝ) < 1 / 144 by norm_num))
  obtain ⟨compact, hcompact, hsmall⟩ := mem_cocompact.mp heventually
  obtain ⟨smallRadius, hsmallRadius, hnormBound⟩ := hcompact.isBounded.exists_pos_norm_le
  let radius := max metricRadius (max inverseRadius smallRadius)
  have hmetricLe : metricRadius ≤ radius := le_max_left _ _
  have hinverseLe : inverseRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hsmallLe : smallRadius ≤ radius := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨radius, hmetricRadius.trans_le hmetricLe, hmetricEnd.trans hmetricLe, ?_⟩
  intro S _ _ _ surface point coordinate hcoordinate hpoint sign
  have htarget : coordinate ∈ endChart.chart.target := by
    rw [endChart.chart_target]
    exact (hmetricEnd.trans hmetricLe).trans_lt hcoordinate
  have houtside : coordinate ∉ compact := fun hmem =>
    (not_le_of_gt (hsmallLe.trans_lt hcoordinate)) (hnormBound coordinate hmem)
  have hnonzero : coordinate ≠ 0 := norm_pos_iff.mp
    ((hmetricRadius.trans_le hmetricLe).trans hcoordinate)
  exact endChart.toSmoothCoordinateChart.quadratic_level_nullExpansion_pos data surface
    htarget hnonzero point hpoint (hmetric coordinate (hmetricLe.trans_lt hcoordinate))
    (hsmall houtside).1.le (hinverse coordinate (hinverseLe.trans_lt hcoordinate)) (hsmall houtside).2 sign

end

end JSPPenrose.AsymptoticEnd
