module

public import JSPPenrose.ConnectionDecay
public import JSPPenrose.CoordinateRegularizedNormDerivative

/-!
The original order-two asymptotic-flatness hypothesis gives uniform
ellipticity on an entire tail, together with the first derivatives of
the inverse metric and the first two derivatives of the original metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Metric Set
open scoped Topology ContDiff Manifold BigOperators RealInnerProductSpace Matrix.Norms.Elementwise

theorem quadratic_bounds_of_norm_sub_one
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint)
    (hclose : ‖coefficient - 1‖ ≤ (1 / 2 : ℝ)) (vector : SpatialPoint) :
    (1 / 2 : ℝ) * ‖vector‖ ^ 2 ≤ ⟪coefficient vector, vector⟫ ∧
      ⟪coefficient vector, vector⟫ ≤ (3 / 2 : ℝ) * ‖vector‖ ^ 2 := by
  have herror : |⟪(coefficient - 1) vector, vector⟫| ≤ (1 / 2 : ℝ) * ‖vector‖ ^ 2 := by
    calc
      _ ≤ ‖(coefficient - 1) vector‖ * ‖vector‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖coefficient - 1‖ * ‖vector‖) * ‖vector‖ :=
        mul_le_mul_of_nonneg_right ((coefficient - 1).le_opNorm vector) (norm_nonneg _)
      _ ≤ ((1 / 2 : ℝ) * ‖vector‖) * ‖vector‖ := by gcongr
      _ = _ := by ring
  have hidentity : ⟪(coefficient - 1) vector, vector⟫ =
      ⟪coefficient vector, vector⟫ - ‖vector‖ ^ 2 := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      inner_sub_left, real_inner_self_eq_norm_sq]
  rw [hidentity] at herror
  exact ⟨by linarith [(abs_le.mp herror).1], by linarith [(abs_le.mp herror).2]⟩

theorem norm_fderiv_tensor_le_of_axis_bounds
    {field : TensorField} {point : SpatialPoint} (hfield : DifferentiableAt ℝ field point)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (haxis : ∀ index, ‖tensorPartialDerivative index field point‖ ≤ bound) :
    ‖fderiv ℝ field point‖ ≤ 3 * bound := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro vector
  have hvector : vector = ∑ index, vector index • spatialDirection index := by
    ext index
    simp [spatialDirection, Finset.sum_apply, Pi.single_apply]
  have haxisSum : fderiv ℝ field point vector =
      ∑ index, vector index • tensorPartialDerivative index field point := by
    conv_lhs => rw [hvector]
    simp only [map_sum, map_smul, tensorPartialDerivative_eq_fderiv hfield]
  rw [haxisSum]
  calc
    _ ≤ ∑ index : SpatialIndex, ‖vector index‖ * bound := by
      apply norm_sum_le_of_le
      intro index _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (haxis index) (norm_nonneg _)
    _ ≤ ∑ _index : SpatialIndex, ‖vector‖ * bound := by
      apply Finset.sum_le_sum
      intro index _
      exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le vector index) hbound
    _ = (3 * bound) * ‖vector‖ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_tail_uniformlyElliptic (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      Elliptic.IsUniformlyElliptic (coordinatePrincipal (endChart.metricInCoordinates data))
        {point : SpatialPoint | radius < ‖point‖} (1 / 2) ∧
      ∀ point : SpatialPoint, radius < ‖point‖ →
        ‖coordinatePrincipal (endChart.metricInCoordinates data) point‖ ≤ 3 / 2 ∧
        ∀ vector : SpatialPoint,
          ⟪coordinatePrincipal (endChart.metricInCoordinates data) point vector, vector⟫ ≤
            (3 / 2 : ℝ) * ‖vector‖ ^ 2 := by
  have hmatrixMap (matrix : CovariantTensor) :
      RegularizedNorm.matrixOperatorMap matrix = Elliptic.matrixCLM matrix := rfl
  have hlimit : Tendsto (coordinatePrincipal (endChart.metricInCoordinates data))
      (cocompact SpatialPoint) (𝓝 1) := by
    have h := (RegularizedNorm.matrixOperatorMap.continuous.tendsto (1 : CovariantTensor)).comp
      (endChart.inverseMetric_tendsto_one data hdecay)
    change Tendsto (fun point => Elliptic.matrixCLM ((endChart.metricInCoordinates data point)⁻¹))
      (cocompact SpatialPoint) (𝓝 (1 : SpatialPoint →L[ℝ] SpatialPoint))
    simpa only [Function.comp_def, hmatrixMap, Elliptic.matrixCLM, map_one] using h
  have hnormLimit : Tendsto
      (fun point => ‖coordinatePrincipal (endChart.metricInCoordinates data) point - 1‖)
      (cocompact SpatialPoint) (𝓝 0) := by
    have hone : Tendsto (fun _ : SpatialPoint => (1 : SpatialPoint →L[ℝ] SpatialPoint))
        (cocompact SpatialPoint) (𝓝 (1 : SpatialPoint →L[ℝ] SpatialPoint)) := tendsto_const_nhds
    simpa only [sub_self, norm_zero] using (hlimit.sub hone).norm
  have hcloseEvent : ∀ᶠ point in cocompact SpatialPoint,
      ‖coordinatePrincipal (endChart.metricInCoordinates data) point - 1‖ < (1 / 2 : ℝ) :=
    hnormLimit.eventually_lt_const (by norm_num)
  obtain ⟨compactSet, hcompact, hcompactBound⟩ := mem_cocompact.mp hcloseEvent
  obtain ⟨compactRadius, hcompactRadius, hnormBound⟩ := hcompact.isBounded.exists_pos_norm_le
  let radius := max compactRadius endChart.radius
  have hclose (point : SpatialPoint) (hpoint : radius < ‖point‖) :
      ‖coordinatePrincipal (endChart.metricInCoordinates data) point - 1‖ ≤ (1 / 2 : ℝ) := by
    have houtside : point ∉ compactSet := by
      intro hmem
      have hlarge : compactRadius < ‖point‖ :=
        (show compactRadius ≤ radius from le_max_left _ _).trans_lt hpoint
      exact (not_le_of_gt hlarge) (hnormBound point hmem)
    exact (hcompactBound houtside).le
  refine ⟨radius, hcompactRadius.trans_le (le_max_left _ _), le_max_right _ _, ?_, ?_⟩
  · refine ⟨by norm_num, ?_, ?_⟩
    · intro point hpoint
      apply coordinatePrincipal_symmetric
      apply endChart.metricInCoordinates_posDef data
      rw [endChart.chart_target]
      change radius < ‖point‖ at hpoint
      exact (show endChart.radius ≤ radius from le_max_right _ _).trans_lt hpoint
    · intro point hpoint vector
      exact (quadratic_bounds_of_norm_sub_one _ (hclose point hpoint) vector).1
  · intro point hpoint
    constructor
    · have htriangle := norm_add_le
        (coordinatePrincipal (endChart.metricInCoordinates data) point - 1) 1
      have hone : ‖(1 : SpatialPoint →L[ℝ] SpatialPoint)‖ = 1 := by simp
      rw [sub_add_cancel, hone] at htriangle
      linarith [hclose point hpoint]
    · intro vector
      exact (quadratic_bounds_of_norm_sub_one _ (hclose point hpoint) vector).2

theorem exists_tail_metric_derivative_bounds (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ rate > (1 / 2 : ℝ), ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ),
      endChart.radius ≤ radius ∧
      Elliptic.IsUniformlyElliptic (coordinatePrincipal (endChart.metricInCoordinates data))
        {point : SpatialPoint | radius < ‖point‖} (1 / 2) ∧
      ∀ point : SpatialPoint, radius < ‖point‖ →
        ‖coordinatePrincipal (endChart.metricInCoordinates data) point‖ ≤ 3 / 2 ∧
        ‖(endChart.metricInCoordinates data point)⁻¹ - 1‖ ≤ constant * ‖point‖ ^ (-rate) ∧
        ‖fderiv ℝ (endChart.metricInCoordinates data) point‖ ≤
          constant * ‖point‖ ^ (-(rate + 1)) ∧
        ‖fderiv ℝ (fderiv ℝ (endChart.metricInCoordinates data)) point‖ ≤
          constant * ‖point‖ ^ (-(rate + 2)) ∧
        ‖fderiv ℝ (fun other => (endChart.metricInCoordinates data other)⁻¹) point‖ ≤
          constant * ‖point‖ ^ (-(rate + 1)) ∧
        ∀ a i j : SpatialIndex,
          ‖coordinateChristoffel (endChart.metricInCoordinates data) point a i j‖ ≤
            constant * ‖point‖ ^ (-(rate + 1)) := by
  obtain ⟨ellipticRadius, hellipticRadius, hellipticEnd, helliptic, hprincipal⟩ :=
    endChart.exists_tail_uniformlyElliptic data hdecay
  obtain ⟨inverseRadius, _hinverseRadius, hinverse⟩ :=
    endChart.exists_radius_inverseMetric_bound data hdecay
  obtain ⟨rate, hrate, hmetric, _htensor⟩ := hdecay
  obtain ⟨constant, hconstant, decayRadius, hdecayRadius, hbound⟩ := hmetric
  let radius := max decayRadius (max inverseRadius ellipticRadius)
  have hdecayLe : decayRadius ≤ radius := le_max_left _ _
  have hinverseLe : inverseRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hellipticLe : ellipticRadius ≤ radius := (le_max_right _ _).trans (le_max_right _ _)
  have hendLe : endChart.radius ≤ radius := hellipticEnd.trans hellipticLe
  refine ⟨rate, hrate, 108 * constant, by positivity, radius,
    hdecayRadius.trans_le hdecayLe, hendLe,
    helliptic.mono (fun _ hp => hellipticLe.trans_lt hp), ?_⟩
  intro point hpoint
  have htarget : point ∈ endChart.chart.target := by
    rw [endChart.chart_target]
    exact hendLe.trans_lt hpoint
  have hsmooth := endChart.metricInCoordinates_contDiffAt data htarget
  have hdet := (endChart.metricInCoordinates_posDef data htarget).det_pos.ne'
  have hinversePoint := hinverse point (hinverseLe.trans_lt hpoint)
  have hmetricValue : ‖endChart.metricInCoordinates data point - 1‖ ≤
      constant * ‖point‖ ^ (-rate) := by
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] using
      hbound 0 (by norm_num) point (hdecayLe.trans_lt hpoint)
  have hfirst : ‖fderiv ℝ (endChart.metricInCoordinates data) point‖ ≤
      constant * ‖point‖ ^ (-(rate + 1)) := by
    simpa only [norm_iteratedFDeriv_one, fderiv_sub_const, Nat.cast_one] using
      hbound 1 (by norm_num) point (hdecayLe.trans_lt hpoint)
  have hsecond : ‖fderiv ℝ (fderiv ℝ (endChart.metricInCoordinates data)) point‖ ≤
      constant * ‖point‖ ^ (-(rate + 2)) := by
    have hsub : iteratedFDeriv ℝ 2 (fun other => endChart.metricInCoordinates data other - 1) point =
        iteratedFDeriv ℝ 2 (endChart.metricInCoordinates data) point := by
      have h := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := 2)
        (f := endChart.metricInCoordinates data) (g := fun _ => (1 : CovariantTensor))
        (hsmooth.of_le (by simp)) contDiffAt_const
      change iteratedFDeriv ℝ 2
          (fun other => endChart.metricInCoordinates data other - (1 : CovariantTensor)) point =
          iteratedFDeriv ℝ 2 (endChart.metricInCoordinates data) point -
            iteratedFDeriv ℝ 2 (fun _ : SpatialPoint => (1 : CovariantTensor)) point at h
      simpa only [iteratedFDeriv_const_of_ne (show 2 ≠ 0 by norm_num), Pi.zero_apply, sub_zero] using h
    have hnormSecond : ‖iteratedFDeriv ℝ 2 (endChart.metricInCoordinates data) point‖ =
        ‖fderiv ℝ (fderiv ℝ (endChart.metricInCoordinates data)) point‖ :=
      (norm_iteratedFDeriv_fderiv (f := endChart.metricInCoordinates data)
        (x := point) (n := 1)).symm.trans (norm_iteratedFDeriv_one _)
    simpa only [hsub, hnormSecond, Nat.cast_ofNat] using
      hbound 2 (by norm_num) point (hdecayLe.trans_lt hpoint)
  have hinverseAxis (index : SpatialIndex) :
      ‖tensorPartialDerivative index (fun other => (endChart.metricInCoordinates data other)⁻¹) point‖ ≤
        36 * constant * ‖point‖ ^ (-(rate + 1)) := by
    calc
      _ ≤ 9 * ‖(endChart.metricInCoordinates data point)⁻¹‖ ^ 2 *
          ‖tensorPartialDerivative index (endChart.metricInCoordinates data) point‖ :=
        norm_tensorPartialDerivative_inverse_le hsmooth hdet index
      _ ≤ 9 * 2 ^ 2 * (constant * ‖point‖ ^ (-(rate + 1))) := by
        gcongr
        exact (tensorPartialDerivative_norm_le (hsmooth.differentiableAt (by simp)) index).trans hfirst
      _ = _ := by ring
  refine ⟨(hprincipal point (hellipticLe.trans_lt hpoint)).1, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ 3 * ‖(endChart.metricInCoordinates data point)⁻¹‖ *
          ‖endChart.metricInCoordinates data point - 1‖ := norm_inverse_sub_one_le _ hdet
      _ ≤ 3 * 2 * (constant * ‖point‖ ^ (-rate)) := by gcongr
      _ ≤ _ := by nlinarith [Real.rpow_nonneg (norm_nonneg point) (-rate)]
  · exact hfirst.trans (by nlinarith [Real.rpow_nonneg (norm_nonneg point) (-(rate + 1))])
  · exact hsecond.trans (by nlinarith [Real.rpow_nonneg (norm_nonneg point) (-(rate + 2))])
  · calc
      _ ≤ 3 * (36 * constant * ‖point‖ ^ (-(rate + 1))) :=
        norm_fderiv_tensor_le_of_axis_bounds
          ((contDiffAt_tensor_inverse hsmooth hdet).differentiableAt (by simp)) (by positivity) hinverseAxis
      _ = _ := by ring
  · intro a i j
    calc
      _ ≤ (9 / 2 : ℝ) * ‖(endChart.metricInCoordinates data point)⁻¹‖ *
          ‖fderiv ℝ (endChart.metricInCoordinates data) point‖ :=
        norm_coordinateChristoffel_le (hsmooth.differentiableAt (by simp)) a i j
      _ ≤ (9 / 2 : ℝ) * 2 * (constant * ‖point‖ ^ (-(rate + 1))) := by gcongr
      _ ≤ _ := by nlinarith [Real.rpow_nonneg (norm_nonneg point) (-(rate + 1))]

end AsymptoticEnd

end

end JSPPenrose
