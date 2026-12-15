module

public import JSPPenrose.PositiveDecayDerivatives
public import JSPPenrose.CoordinateLaplacian

/-!
The coordinate Laplacian differs from the Euclidean Laplacian by terms
controlled by the inverse-metric error, the first metric derivative and
the first two scalar derivatives. On the asymptotic end this gains the
metric's decay rate over the scalar's Euclidean second derivatives.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

def euclideanLaplacian (function : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  ∑ i, partialDerivative i (partialDerivative i function) point

theorem norm_secondPartialDerivative_le {function : SpatialPoint → ℝ}
    {point : SpatialPoint} (hsmooth : ContDiffAt ℝ 2 function point) (i j : SpatialIndex) :
    ‖partialDerivative i (partialDerivative j function) point‖ ≤
      ‖iteratedFDeriv ℝ 2 function point‖ := by
  have hpartial : iteratedFDeriv ℝ 2 function point
      (fun a : Fin 2 => spatialDirection (![i, j] a)) =
      partialDerivative i (partialDerivative j function) point := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using
      iteratedFDeriv_two_partial hsmooth ![i, j]
  rw [← hpartial]
  simpa [spatialDirection] using
    (iteratedFDeriv ℝ 2 function point).le_opNorm
      (fun a : Fin 2 => spatialDirection (![i, j] a))

theorem coordinateLaplacian_sub_euclidean (metric : TensorField)
    (function : SpatialPoint → ℝ) (point : SpatialPoint) :
    coordinateLaplacian metric function point - euclideanLaplacian function point =
      (∑ i, ∑ j, ((metric point)⁻¹ - 1) i j *
        partialDerivative i (partialDerivative j function) point) -
      ∑ i, ∑ j, ∑ a, (metric point)⁻¹ i j * coordinateChristoffel metric point a i j *
        partialDerivative a function point := by
  have hflat : euclideanLaplacian function point =
      ∑ i, ∑ j, (1 : CovariantTensor) i j *
        partialDerivative i (partialDerivative j function) point := by
    simp [euclideanLaplacian, Matrix.one_apply]
  rw [hflat]
  simp only [coordinateLaplacian, tensorTrace, coordinateHessian, Matrix.sub_apply,
    mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [mul_assoc]
  ring

theorem norm_coordinateLaplacian_sub_euclidean_le {metric : TensorField}
    {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hmetric : DifferentiableAt ℝ metric point) (hfunction : ContDiffAt ℝ 2 function point) :
    ‖coordinateLaplacian metric function point - euclideanLaplacian function point‖ ≤
      9 * ‖(metric point)⁻¹ - 1‖ * ‖iteratedFDeriv ℝ 2 function point‖ +
        (243 / 2 : ℝ) * ‖(metric point)⁻¹‖ ^ 2 * ‖fderiv ℝ metric point‖ *
          ‖fderiv ℝ function point‖ := by
  rw [coordinateLaplacian_sub_euclidean]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · calc
      _ ≤ ∑ _i : SpatialIndex, ∑ _j : SpatialIndex,
          ‖(metric point)⁻¹ - 1‖ * ‖iteratedFDeriv ℝ 2 function point‖ := by
        apply norm_sum_le_of_le
        intro i _
        apply norm_sum_le_of_le
        intro j _
        rw [norm_mul]
        exact mul_le_mul (Matrix.norm_apply_le_norm _)
          (norm_secondPartialDerivative_le hfunction i j) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp; ring
  · calc
      _ ≤ ∑ _i : SpatialIndex, ∑ _j : SpatialIndex, ∑ _a : SpatialIndex,
          ‖(metric point)⁻¹‖ *
            ((9 / 2 : ℝ) * ‖(metric point)⁻¹‖ * ‖fderiv ℝ metric point‖) *
              ‖fderiv ℝ function point‖ := by
        apply norm_sum_le_of_le
        intro i _
        apply norm_sum_le_of_le
        intro j _
        apply norm_sum_le_of_le
        intro a _
        rw [norm_mul, norm_mul]
        exact mul_le_mul
          (mul_le_mul (Matrix.norm_apply_le_norm _)
            (norm_coordinateChristoffel_le hmetric a i j) (norm_nonneg _) (norm_nonneg _))
          (norm_partialDerivative_le function point a) (norm_nonneg _) (by positivity)
      _ = _ := by simp; ring

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_laplacian_comparison_rate (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ metricRate > (1 / 2 : ℝ),
      ∀ (function : SpatialPoint → ℝ) (rate : ℝ),
      (∀ point ∈ endChart.chart.target, ContDiffAt ℝ 2 function point) →
      DerivativeDecay 2 rate function →
      DerivativeDecay 0 (metricRate + rate + 2)
        (fun point => coordinateLaplacian (endChart.metricInCoordinates data) function point -
          euclideanLaplacian function point) := by
  obtain ⟨metricRate, hmetricRate, metricConstant, hmetricConstant,
    metricRadius, hmetricRadius, hrend, hmetric⟩ :=
      endChart.exists_inverseMetric_and_connection_decay data hdecay
  obtain ⟨inverseRadius, _, hinverse⟩ := endChart.exists_radius_inverseMetric_bound data hdecay
  refine ⟨metricRate, hmetricRate, ?_⟩
  intro function rate hsmooth hfunction
  obtain ⟨scalarConstant, hscalarConstant, scalarRadius, _, hscalar⟩ := hfunction
  let radius := max metricRadius (max inverseRadius scalarRadius)
  refine ⟨495 * metricConstant * scalarConstant, by positivity,
    radius, hmetricRadius.trans_le (le_max_left _ _), ?_⟩
  intro order horder point hpoint
  have hzero : order = 0 := Nat.eq_zero_of_le_zero horder
  subst order
  simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero]
  have hm := (le_max_left metricRadius (max inverseRadius scalarRadius)).trans_lt hpoint
  have hi := (le_max_left inverseRadius scalarRadius).trans_lt
    ((le_max_right metricRadius (max inverseRadius scalarRadius)).trans_lt hpoint)
  have hs := (le_max_right inverseRadius scalarRadius).trans_lt
    ((le_max_right metricRadius (max inverseRadius scalarRadius)).trans_lt hpoint)
  have htarget : point ∈ endChart.chart.target := by
    simpa only [endChart.chart_target, mem_ofPred_eq] using hrend.trans_lt hm
  have hp := hmetricRadius.trans hm
  have hfirst : ‖fderiv ℝ function point‖ ≤
      scalarConstant * ‖point‖ ^ (-(rate + 1)) := by
    simpa only [norm_iteratedFDeriv_one, Nat.cast_one] using hscalar 1 (by norm_num) point hs
  have hsecond : ‖iteratedFDeriv ℝ 2 function point‖ ≤
      scalarConstant * ‖point‖ ^ (-(rate + 2)) := by
    simpa only [Nat.cast_ofNat] using hscalar 2 (by norm_num) point hs
  have hprincipalPower : ‖point‖ ^ (-metricRate) * ‖point‖ ^ (-(rate + 2)) =
      ‖point‖ ^ (-(metricRate + rate + 2)) := by
    rw [← Real.rpow_add hp]
    congr 1
    ring
  have hconnectionPower : ‖point‖ ^ (-(metricRate + 1)) * ‖point‖ ^ (-(rate + 1)) =
      ‖point‖ ^ (-(metricRate + rate + 2)) := by
    rw [← Real.rpow_add hp]
    congr 1
    ring
  calc
    _ ≤ 9 * ‖(endChart.metricInCoordinates data point)⁻¹ - 1‖ *
          ‖iteratedFDeriv ℝ 2 function point‖ +
        (243 / 2 : ℝ) * ‖(endChart.metricInCoordinates data point)⁻¹‖ ^ 2 *
          ‖fderiv ℝ (endChart.metricInCoordinates data) point‖ * ‖fderiv ℝ function point‖ :=
      norm_coordinateLaplacian_sub_euclidean_le
        ((endChart.metricInCoordinates_contDiffAt data htarget).differentiableAt (by simp))
        (hsmooth point htarget)
    _ ≤ 9 * (metricConstant * ‖point‖ ^ (-metricRate)) *
          (scalarConstant * ‖point‖ ^ (-(rate + 2))) +
        (243 / 2 : ℝ) * 2 ^ 2 *
          (metricConstant * ‖point‖ ^ (-(metricRate + 1))) *
            (scalarConstant * ‖point‖ ^ (-(rate + 1))) := by
      gcongr
      · exact (hmetric point hm).1
      · exact hinverse point hi
      · exact (hmetric point hm).2.1
    _ = _ := by
      calc
        _ = 9 * metricConstant * scalarConstant *
              (‖point‖ ^ (-metricRate) * ‖point‖ ^ (-(rate + 2))) +
            486 * metricConstant * scalarConstant *
              (‖point‖ ^ (-(metricRate + 1)) * ‖point‖ ^ (-(rate + 1))) := by ring
        _ = _ := by rw [hprincipalPower, hconnectionPower]; ring

end AsymptoticEnd

end

end JSPPenrose
