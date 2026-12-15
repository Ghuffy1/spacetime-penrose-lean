import JSPPenrose.ProfileTensorPointwiseBounds
import JSPPenrose.ProfileQuadraticAlgebra

/-! The original intrinsic profile quadratic has quadratic growth in the differentiated data. -/



set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.IntrinsicFixedProfileSecondMap

noncomputable section
set_option maxHeartbeats 1400000

open Bundle Manifold
open CoupledWarp
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
theorem exists_uniform_profile_quadratic_growth
    (scale : ℝ) (hscale : 0 < scale) (gradientBound tensorBound : ℝ)
    (hgradientBound : 0 ≤ gradientBound) (htensorBound : 0 ≤ tensorBound) :
    ∃ bound ≥ (0 : ℝ), ∀ (data : SmoothInitialData M) (prescribed function : M → ℝ) (point : M),
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point →
      data.tangentNorm point (data.gradient function point) ≤ gradientBound →
      (∀ first second : SpatialTangent point,
        |data.secondFundamentalForm point first second| ≤
          tensorBound * data.tangentNorm point first * data.tangentNorm point second) →
      |quadratic data prescribed function scale hscale point| ≤
        bound * (1 + data.tangentNorm point (data.gradient prescribed point) ^ 2 +
          data.intrinsicTensorNormSq (data.hessianTensor function) point) := by
  let slopeBound := Real.exp 1 * gradientBound
  let heightBound := 1 + (Real.exp 1 ^ 2 / 4) * gradientBound
  let sumBound := tensorBound + Real.exp 1
  let differenceBound := sumBound + 2 * scale * heightBound * slopeBound
  let quotientBound := (scale + 4) / 4
  let correctionBound := quotientBound * Real.exp 1 ^ 2
  let traceBound := (3 + correctionBound * gradientBound ^ 2) * sumBound
  let quadraticBound := 9 * differenceBound ^ 2 + 8 * differenceBound * slopeBound * heightBound +
    4 * (scale + 1) * (1 + slopeBound ^ 2) * heightBound ^ 2 +
    traceBound * (traceBound + quotientBound * sumBound * slopeBound ^ 2 +
      2 * (scale + 1) * slopeBound * heightBound)
  have hslopeBound : 0 ≤ slopeBound := by dsimp only [slopeBound]; positivity
  have hheightBound : 0 ≤ heightBound := by dsimp only [heightBound]; positivity
  have hsumBound : 0 ≤ sumBound := by dsimp only [sumBound]; positivity
  have hdifferenceBound : 0 ≤ differenceBound := by dsimp only [differenceBound]; positivity
  have hquotientBound : 0 ≤ quotientBound := by dsimp only [quotientBound]; positivity
  have hcorrectionBound : 0 ≤ correctionBound := mul_nonneg hquotientBound (sq_nonneg _)
  have htraceBound : 0 ≤ traceBound := by dsimp only [traceBound]; positivity
  have hquadraticBound : 0 ≤ quadraticBound := by dsimp only [quadraticBound]; positivity
  refine ⟨3 * quadraticBound, mul_nonneg (by norm_num) hquadraticBound, ?_⟩
  intro data prescribed function point hprescribed hfunction hgradient htensor
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let size := 1 + data.tangentNorm point (data.gradient prescribed point) +
    Real.sqrt (data.intrinsicTensorNormSq (data.hessianTensor function) point)
  let slope := slopeVector data prescribed function scale hscale point
  let heightGradient := data.gradient (height data prescribed function scale hscale) point
  have hsize : 0 ≤ size := add_nonneg
    (add_nonneg zero_le_one (data.tangentNorm_nonneg _ _)) (Real.sqrt_nonneg _)
  obtain ⟨hslope, hheight, hsum, hdifference⟩ := profile_tensor_pointwise_bounds data prescribed function
    scale hscale hprescribed hfunction gradientBound tensorBound hgradientBound htensorBound hgradient htensor
  have hsumNorm : ∀ first second : SpatialTangent point,
      |sumTensor data prescribed function scale hscale point first second| ≤
        (sumBound * size) * ‖first‖ * ‖second‖ := by
    intro first second
    simpa only [size,data.tangentNorm_eq_bundle_norm] using! hsum first second
  have hdifferenceNorm : ∀ first second : SpatialTangent point,
      |differenceTensor data prescribed function scale hscale point first second| ≤
        (differenceBound * size) * ‖first‖ * ‖second‖ := by
    intro first second
    simpa only [size,data.tangentNorm_eq_bundle_norm] using! hdifference first second
  have hsumContractions := MetricContraction.contractions_bound_of_pair_bound
    (sumTensor data prescribed function scale hscale point) (sumBound * size)
    (mul_nonneg hsumBound hsize) hsumNorm
  have hdiffContractions := MetricContraction.contractions_bound_of_pair_bound
    (differenceTensor data prescribed function scale hscale point) (differenceBound * size)
    (mul_nonneg hdifferenceBound hsize) hdifferenceNorm
  have hdimension : Module.finrank ℝ (SpatialTangent point) = 3 := by
    change Module.finrank ℝ SpatialPoint = 3
    simp [SpatialPoint]
  have hsumTrace : |data.intrinsicTrace (sumTensor data prescribed function scale hscale) point| ≤
      3 * sumBound * size := by
    simpa only [SmoothInitialData.intrinsicTrace, hdimension, Nat.cast_ofNat, ← mul_assoc] using hsumContractions.1
  have hdiffTrace : |data.intrinsicTrace (differenceTensor data prescribed function scale hscale) point| ≤
      3 * differenceBound * size := by
    simpa only [SmoothInitialData.intrinsicTrace, hdimension, Nat.cast_ofNat, ← mul_assoc] using hdiffContractions.1
  have hdiffNorm : |data.intrinsicTensorNormSq (differenceTensor data prescribed function scale hscale) point| ≤
      9 * differenceBound ^ 2 * size ^ 2 := by
    rw [abs_of_nonneg (data.intrinsicTensorNormSq_nonneg _ _)]
    have h := hdiffContractions.2
    simp only [hdimension, Nat.cast_ofNat, mul_pow] at h
    exact h.trans_eq (by ring)
  have hnormHeight : |data.metric.inner point heightGradient heightGradient| ≤
      heightBound ^ 2 * size ^ 2 := by
    rw [← data.tangentNorm_sq, abs_of_nonneg (sq_nonneg _)]
    have h := (sq_le_sq₀ (data.tangentNorm_nonneg _ _) (mul_nonneg hheightBound hsize)).mpr hheight
    simpa only [mul_pow] using h
  have hnormPair : |data.metric.inner point slope heightGradient| ≤ slopeBound * heightBound * size := by
    have h := abs_real_inner_le_norm slope heightGradient
    rw [← data.tangentNorm_eq_bundle_norm, ← data.tangentNorm_eq_bundle_norm] at h
    exact h.trans (by
      have hproduct := mul_le_mul hslope hheight (data.tangentNorm_nonneg _ _) hslopeBound
      convert hproduct using 1; ring)
  have hdiffPair : |differenceTensor data prescribed function scale hscale point slope heightGradient| ≤
      differenceBound * slopeBound * heightBound * size ^ 2 := by
    apply (hdifference slope heightGradient).trans
    have hproduct := mul_le_mul hslope hheight (data.tangentNorm_nonneg _ _) hslopeBound
    have h := mul_le_mul_of_nonneg_left hproduct (mul_nonneg hdifferenceBound hsize)
    convert h using 1 <;> ring
  have hsumPair : |sumTensor data prescribed function scale hscale point slope slope| ≤
      sumBound * slopeBound ^ 2 * size := by
    apply (hsum slope slope).trans
    have hproduct := mul_le_mul hslope hslope (data.tangentNorm_nonneg _ _) hslopeBound
    have h := mul_le_mul_of_nonneg_left hproduct (mul_nonneg hsumBound hsize)
    convert h using 1 <;> ring
  obtain ⟨_, _, hpNonnegative, hpUpper, hresponse, hcNonnegative, hcUpper⟩ :=
    profile_scalar_coefficient_bounds data prescribed function scale hscale point
  have htrace : |traceValue data prescribed function scale hscale point| ≤ traceBound * size := by
    rw [traceValue_eq_sumTensor]
    apply (abs_sub _ _).trans
    have hsumGradient : |sumTensor data prescribed function scale hscale point
        (data.gradient function point) (data.gradient function point)| ≤
        (sumBound * size) * gradientBound ^ 2 := by
      apply (hsum (data.gradient function point) (data.gradient function point)).trans
      have hproduct := mul_le_mul hgradient hgradient (data.tangentNorm_nonneg _ _) hgradientBound
      have h := mul_le_mul_of_nonneg_left hproduct (mul_nonneg hsumBound hsize)
      convert h using 1 <;> ring
    have hcorrection := abs_le_mul_of_abs_le (show |correction data prescribed function scale hscale point| ≤
      correctionBound by rw [abs_of_nonneg hcNonnegative]; exact hcUpper) hsumGradient
    have h := add_le_add hsumTrace hcorrection
    convert h using 1; dsimp only [traceBound]; ring
  have hquotient : |(profileSlope scale (height data prescribed function scale hscale point) + 4) /
      normSquareResponse (profileLapse scale) (height data prescribed function scale hscale point)
        (slopeNormSq data function point)| ≤ quotientBound := by
    rw [abs_of_nonneg (div_nonneg (by linarith only [hpNonnegative]) (by linarith only [hresponse]))]
    exact div_le_div₀ (by linarith only [hscale]) (add_le_add_left hpUpper 4) (by norm_num) hresponse
  have hquadratic := profile_quadratic_growth_algebra size differenceBound slopeBound heightBound traceBound sumBound
    scale quotientBound hsize hdifferenceBound hslopeBound hheightBound htraceBound hsumBound hscale.le hquotientBound
    (data.intrinsicTensorNormSq (differenceTensor data prescribed function scale hscale) point)
    (data.intrinsicTrace (differenceTensor data prescribed function scale hscale) point)
    (differenceTensor data prescribed function scale hscale point slope heightGradient)
    (data.metric.inner point slope heightGradient) (data.metric.inner point heightGradient heightGradient)
    (traceValue data prescribed function scale hscale point)
    (sumTensor data prescribed function scale hscale point slope slope)
    (profileSlope scale (height data prescribed function scale hscale point))
    ((profileSlope scale (height data prescribed function scale hscale point) + 4) /
      normSquareResponse (profileLapse scale) (height data prescribed function scale hscale point)
        (slopeNormSq data function point))
    hdiffNorm hdiffTrace hdiffPair hnormPair hnormHeight htrace hsumPair
    (by rw [abs_of_nonneg hpNonnegative]; exact hpUpper) hquotient
  have hsizeSquare : size ^ 2 ≤ 3 * (1 + data.tangentNorm point (data.gradient prescribed point) ^ 2 +
      data.intrinsicTensorNormSq (data.hessianTensor function) point) := by
    have hsqrt := Real.sq_sqrt (data.intrinsicTensorNormSq_nonneg (data.hessianTensor function) point)
    dsimp only [size]
    nlinarith only [hsqrt, sq_nonneg (1 - data.tangentNorm point (data.gradient prescribed point)),
      sq_nonneg (1 - Real.sqrt (data.intrinsicTensorNormSq (data.hessianTensor function) point)),
      sq_nonneg (data.tangentNorm point (data.gradient prescribed point) -
        Real.sqrt (data.intrinsicTensorNormSq (data.hessianTensor function) point))]
  calc
    _ ≤ quadraticBound * size ^ 2 := hquadratic
    _ ≤ quadraticBound * (3 * (1 + data.tangentNorm point (data.gradient prescribed point) ^ 2 +
        data.intrinsicTensorNormSq (data.hessianTensor function) point)) :=
      mul_le_mul_of_nonneg_left hsizeSquare hquadraticBound
    _ = _ := by ring

end

end JSPPenrose.IntrinsicFixedProfileSecondMap
