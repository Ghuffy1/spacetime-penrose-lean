module

public import JSPPenrose.PositiveDecayWeight

/-!
A positive regularization of the second fundamental form's Hilbert-Schmidt
norm gives a smooth dominating drift. Coordinate estimates transfer the
original tensor decay to this coefficient.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def regularizedDrift (data : SmoothInitialData M) (regularizer : M → ℝ) (point : M) : ℝ :=
  Real.sqrt (data.intrinsicTensorNormSq data.secondFundamentalForm point + regularizer point ^ 2)

theorem regularizedDrift_pos (data : SmoothInitialData M) (regularizer : M → ℝ)
    {point : M} (hpositive : 0 < regularizer point) : 0 < data.regularizedDrift regularizer point := by
  apply Real.sqrt_pos.mpr
  exact add_pos_of_nonneg_of_pos (data.intrinsicTensorNormSq_nonneg _ point) (pow_pos hpositive 2)

theorem regularizedDrift_dominates (data : SmoothInitialData M) (regularizer : M → ℝ) (point : M) :
    Real.sqrt (data.intrinsicTensorNormSq data.secondFundamentalForm point) ≤
      data.regularizedDrift regularizer point := by
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem regularizedDrift_le (data : SmoothInitialData M) (regularizer : M → ℝ) (point : M) :
    data.regularizedDrift regularizer point ≤
      Real.sqrt (data.intrinsicTensorNormSq data.secondFundamentalForm point) + ‖regularizer point‖ := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · have hroot := Real.sq_sqrt (data.intrinsicTensorNormSq_nonneg data.secondFundamentalForm point)
    have hnorm : ‖regularizer point‖ ^ 2 = regularizer point ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (data.intrinsicTensorNormSq data.secondFundamentalForm point))
      (norm_nonneg (regularizer point))]

theorem regularizedDrift_smooth (data : SmoothInitialData M) (regularizer : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hpositive : ∀ point, 0 < regularizer point) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.regularizedDrift regularizer) := by
  intro point
  have hsum := (data.intrinsicTensorNormSq_smoothAt (data.tensor_smooth.contMDiffAt (x := point))).add
    ((hsmooth.contMDiffAt (x := point)).pow 2)
  have hbase : 0 < data.intrinsicTensorNormSq data.secondFundamentalForm point + regularizer point ^ 2 :=
    add_pos_of_nonneg_of_pos (data.intrinsicTensorNormSq_nonneg _ point) (pow_pos (hpositive point) 2)
  exact (Real.contDiffAt_sqrt hbase.ne').contMDiffAt.comp point hsum

end SmoothInitialData

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem secondFundamentalNorm_le_coordinates (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    {point : SpatialPoint} (hpoint : point ∈ endChart.chart.target)
    (hinverse : ‖(endChart.metricInCoordinates data point)⁻¹‖ ≤ 2) :
    Real.sqrt (data.intrinsicTensorNormSq data.secondFundamentalForm (endChart.chart.symm point)) ≤
      18 * ‖endChart.tensorInCoordinates data point‖ := by
  have hcoordinates := endChart.intrinsicTensorNormSq_eq_coordinates data data.secondFundamentalForm hpoint
  simp only [tensorComponents_secondFundamentalForm] at hcoordinates
  have hinverseSquare : ‖(endChart.metricInCoordinates data point)⁻¹‖ ^ 2 ≤ 4 := by
    exact (pow_le_pow_left₀ (norm_nonneg _) hinverse 2).trans_eq (by norm_num)
  have hbound : data.intrinsicTensorNormSq data.secondFundamentalForm (endChart.chart.symm point) ≤
      324 * ‖endChart.tensorInCoordinates data point‖ ^ 2 := by
    rw [hcoordinates]
    calc
      _ ≤ ‖tensorNormSq (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) point‖ :=
        le_abs_self _
      _ ≤ 81 * ‖(endChart.metricInCoordinates data point)⁻¹‖ ^ 2 *
          ‖endChart.tensorInCoordinates data point‖ ^ 2 := norm_tensorNormSq_le _ _ point
      _ ≤ 81 * 4 * ‖endChart.tensorInCoordinates data point‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinverseSquare (by norm_num)) (sq_nonneg _)
      _ = _ := by ring
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [hbound]⟩

theorem regularizedDrift_decay (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (regularizer : M → ℝ) (rate : ℝ)
    (htensor : TensorDecay 1 rate (endChart.tensorInCoordinates data))
    (hregularizer : DerivativeDecay 0 rate (regularizer ∘ endChart.chart.symm)) :
    DerivativeDecay 0 rate (data.regularizedDrift regularizer ∘ endChart.chart.symm) := by
  obtain ⟨tensorConstant, htensorConstant, tensorRadius, _, htensorBound⟩ := tensorDecay_value_bound htensor
  obtain ⟨regularizerConstant, hregularizerConstant, regularizerRadius, _, hregularizerBound⟩ := hregularizer
  obtain ⟨inverseRadius, _, hinverse⟩ := endChart.exists_radius_inverseMetric_bound data hdecay
  let radius := max endChart.radius (max tensorRadius (max regularizerRadius inverseRadius))
  have hrend : endChart.radius ≤ radius := le_max_left _ _
  have hrtensor : tensorRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hrregularizer : regularizerRadius ≤ radius :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hrinverse : inverseRadius ≤ radius :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨18 * tensorConstant + regularizerConstant, by positivity,
    radius, endChart.radius_pos.trans_le hrend, ?_⟩
  intro order horder point hpoint
  have hzero : order = 0 := Nat.eq_zero_of_le_zero horder
  subst order
  simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero, Function.comp_def]
  have hnonnegative : 0 ≤ data.regularizedDrift regularizer (endChart.chart.symm point) :=
    Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg hnonnegative]
  have htarget : point ∈ endChart.chart.target := by
    simpa only [endChart.chart_target, mem_ofPred_eq] using hrend.trans_lt hpoint
  have hr : ‖regularizer (endChart.chart.symm point)‖ ≤ regularizerConstant * ‖point‖ ^ (-rate) := by
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero, Function.comp_def] using
      hregularizerBound 0 (by rfl) point (hrregularizer.trans_lt hpoint)
  calc
    _ ≤ Real.sqrt (data.intrinsicTensorNormSq data.secondFundamentalForm (endChart.chart.symm point)) +
        ‖regularizer (endChart.chart.symm point)‖ := data.regularizedDrift_le regularizer _
    _ ≤ 18 * ‖endChart.tensorInCoordinates data point‖ + ‖regularizer (endChart.chart.symm point)‖ :=
      add_le_add (endChart.secondFundamentalNorm_le_coordinates data htarget
        (hinverse point (hrinverse.trans_lt hpoint))) le_rfl
    _ ≤ 18 * (tensorConstant * ‖point‖ ^ (-rate)) + regularizerConstant * ‖point‖ ^ (-rate) :=
      add_le_add (mul_le_mul_of_nonneg_left (htensorBound point (hrtensor.trans_lt hpoint)) (by norm_num)) hr
    _ = _ := by ring

end AsymptoticEnd

end

end JSPPenrose
