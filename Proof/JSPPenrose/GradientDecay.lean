module

public import JSPPenrose.ConformalLaplacianCharges

/-!
Metric gradient estimates for the scalar conformal direction. The
inverse-metric coordinate formula gives an inverse-square norm bound
from the direction's first-order inverse-radius decay.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem gradientNorm_continuous (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) :
    Continuous (fun point => data.tangentNorm point (data.gradient function point)) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hsquare : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun point =>
      data.metric.inner point (data.gradient function point) (data.gradient function point)) := by
    intro point
    exact (data.gradient_smooth (hsmooth.contMDiffAt (x := point))).inner_bundle
      (data.gradient_smooth (hsmooth.contMDiffAt (x := point)))
  exact hsquare.continuous.sqrt

def regularizedGradientNorm (data : SmoothInitialData M) (function regularizer : M → ℝ)
    (point : M) : ℝ :=
  Real.sqrt (data.tangentNorm point (data.gradient function point) ^ 2 + regularizer point ^ 2)

theorem regularizedGradientNorm_continuous (data : SmoothInitialData M)
    (function regularizer : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (hregularizer : Continuous regularizer) :
    Continuous (data.regularizedGradientNorm function regularizer) :=
  (((data.gradientNorm_continuous function hsmooth).pow 2).add (hregularizer.pow 2)).sqrt

theorem regularizedGradientNorm_le (data : SmoothInitialData M)
    (function regularizer : M → ℝ) (point : M) :
    data.regularizedGradientNorm function regularizer point ≤
      data.tangentNorm point (data.gradient function point) + ‖regularizer point‖ := by
  unfold regularizedGradientNorm
  apply (Real.sqrt_le_iff).mpr
  constructor
  · exact add_nonneg (data.tangentNorm_nonneg _ _) (norm_nonneg _)
  · have hgradient := data.tangentNorm_nonneg point (data.gradient function point)
    have hregularizer := norm_nonneg (regularizer point)
    have hsquare : ‖regularizer point‖ ^ 2 = regularizer point ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [mul_nonneg hgradient hregularizer]

end SmoothInitialData

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem gradientNorm_sq_eq_coordinates (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {point : SpatialPoint} (hpoint : point ∈ endChart.chart.target) :
    data.tangentNorm (endChart.chart.symm point) (data.gradient function (endChart.chart.symm point)) ^ 2 =
      ∑ i, ∑ j, (endChart.metricInCoordinates data point)⁻¹ i j *
        partialDerivative j (function ∘ endChart.chart.symm) point *
        partialDerivative i (function ∘ endChart.chart.symm) point := by
  rw [data.tangentNorm_sq, data.gradient_pairing,
    endChart.gradient_eq_coordinates data function hsmooth hpoint]
  simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [endChart.coordinateVector_derivative _ hpoint (hsmooth.mdifferentiableAt (by simp))]
  simp only [coordinateGradient, Finset.sum_mul]

theorem gradientNorm_le_fderiv (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {point : SpatialPoint} (hpoint : point ∈ endChart.chart.target)
    (hinverse : ‖(endChart.metricInCoordinates data point)⁻¹‖ ≤ 2) :
    data.tangentNorm (endChart.chart.symm point) (data.gradient function (endChart.chart.symm point)) ≤
      5 * ‖fderiv ℝ (function ∘ endChart.chart.symm) point‖ := by
  have hsquare :
      data.tangentNorm (endChart.chart.symm point) (data.gradient function (endChart.chart.symm point)) ^ 2 ≤
        18 * ‖fderiv ℝ (function ∘ endChart.chart.symm) point‖ ^ 2 := by
    rw [endChart.gradientNorm_sq_eq_coordinates data function hsmooth hpoint]
    calc
      _ ≤ ‖∑ i, ∑ j, (endChart.metricInCoordinates data point)⁻¹ i j *
          partialDerivative j (function ∘ endChart.chart.symm) point *
          partialDerivative i (function ∘ endChart.chart.symm) point‖ := le_abs_self _
      _ ≤ ∑ _i : SpatialIndex, ∑ _j : SpatialIndex,
          2 * ‖fderiv ℝ (function ∘ endChart.chart.symm) point‖ ^ 2 := by
        apply norm_sum_le_of_le
        intro i _
        apply norm_sum_le_of_le
        intro j _
        simp only [norm_mul, pow_two]
        rw [← mul_assoc]
        gcongr
        · exact (Matrix.norm_apply_le_norm _).trans hinverse
        · exact norm_partialDerivative_le _ _ j
        · exact norm_partialDerivative_le _ _ i
      _ = _ := by simp [Finset.sum_const]; ring
  have hnonnegative := data.tangentNorm_nonneg (endChart.chart.symm point)
    (data.gradient function (endChart.chart.symm point))
  nlinarith [norm_nonneg (fderiv ℝ (function ∘ endChart.chart.symm) point)]

theorem exists_radius_gradientNorm_bound (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hdecay : endChart.HasRequiredDecay data)
    (hfunction : DerivativeDecay 1 1 (function ∘ endChart.chart.symm)) :
    ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      ∀ point : SpatialPoint, radius < ‖point‖ →
        data.tangentNorm (endChart.chart.symm point) (data.gradient function (endChart.chart.symm point)) ≤
          constant * ‖point‖ ^ (-2 : ℝ) := by
  obtain ⟨constant, hconstant, derivativeRadius, hderivativeRadius, hbound⟩ := hfunction
  obtain ⟨inverseRadius, _, hinverse⟩ := endChart.exists_radius_inverseMetric_bound data hdecay
  let radius := max endChart.radius (max derivativeRadius inverseRadius)
  have hrend : endChart.radius ≤ radius := le_max_left _ _
  have hrderivative : derivativeRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hrinverse : inverseRadius ≤ radius := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨5 * constant, by positivity, radius, endChart.radius_pos.trans_le hrend, hrend, ?_⟩
  intro point hpoint
  have htarget : point ∈ endChart.chart.target := by
    simpa only [endChart.chart_target, mem_ofPred_eq] using hrend.trans_lt hpoint
  have hderivative : ‖fderiv ℝ (function ∘ endChart.chart.symm) point‖ ≤
      constant * ‖point‖ ^ (-2 : ℝ) := by
    simpa only [norm_iteratedFDeriv_one, Nat.cast_one, one_add_one_eq_two] using
      hbound 1 (by rfl) point (hrderivative.trans_lt hpoint)
  calc
    _ ≤ 5 * ‖fderiv ℝ (function ∘ endChart.chart.symm) point‖ :=
      endChart.gradientNorm_le_fderiv data function hsmooth htarget
        (hinverse point (hrinverse.trans_lt hpoint))
    _ ≤ 5 * (constant * ‖point‖ ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left hderivative (by norm_num)
    _ = _ := by ring

end AsymptoticEnd

end

end JSPPenrose
