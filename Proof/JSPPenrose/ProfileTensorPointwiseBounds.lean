import JSPPenrose.ProfileScalarCoefficientBounds
import JSPPenrose.ProfileHeightGradientBound
import FrozenWithinSource

/-! Pointwise first-jet bounds for the actual sum and difference tensors. -/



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
theorem profile_tensor_pointwise_bounds
    (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) {point : M}
    (hprescribed : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    (gradientBound tensorBound : ℝ) (hgradientBound : 0 ≤ gradientBound) (htensorBound : 0 ≤ tensorBound)
    (hgradient : data.tangentNorm point (data.gradient function point) ≤ gradientBound)
    (htensor : ∀ first second : SpatialTangent point,
      |data.secondFundamentalForm point first second| ≤
        tensorBound * data.tangentNorm point first * data.tangentNorm point second) :
    let size := 1 + data.tangentNorm point (data.gradient prescribed point) +
      Real.sqrt (data.intrinsicTensorNormSq (data.hessianTensor function) point)
    let slopeBound := Real.exp 1 * gradientBound
    let heightBound := 1 + (Real.exp 1 ^ 2 / 4) * gradientBound
    let sumBound := tensorBound + Real.exp 1
    let differenceBound := sumBound + 2 * scale * heightBound * slopeBound
    data.tangentNorm point (slopeVector data prescribed function scale hscale point) ≤ slopeBound ∧
      data.tangentNorm point (data.gradient (height data prescribed function scale hscale) point) ≤
        heightBound * size ∧
      (∀ first second : SpatialTangent point,
        |sumTensor data prescribed function scale hscale point first second| ≤
          (sumBound * size) * data.tangentNorm point first * data.tangentNorm point second) ∧
      ∀ first second : SpatialTangent point,
        |differenceTensor data prescribed function scale hscale point first second| ≤
          (differenceBound * size) * data.tangentNorm point first * data.tangentNorm point second := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let z := data.tangentNorm point (data.gradient prescribed point)
  let h := Real.sqrt (data.intrinsicTensorNormSq (data.hessianTensor function) point)
  let size := 1 + z + h
  let slopeBound := Real.exp 1 * gradientBound
  let heightBound := 1 + (Real.exp 1 ^ 2 / 4) * gradientBound
  let sumBound := tensorBound + Real.exp 1
  let differenceBound := sumBound + 2 * scale * heightBound * slopeBound
  have hz : 0 ≤ z := data.tangentNorm_nonneg _ _
  have hh : 0 ≤ h := Real.sqrt_nonneg _
  have hsize : 1 ≤ size := by dsimp only [size]; linarith only [hz, hh]
  have hzsize : z ≤ size := by dsimp only [size]; linarith only [hh]
  have hhsize : h ≤ size := by dsimp only [size]; linarith only [hz]
  have hslopeBound : 0 ≤ slopeBound := by dsimp only [slopeBound]; positivity
  have hheightBound : 0 ≤ heightBound := by dsimp only [heightBound]; positivity
  have hsumBound : 0 ≤ sumBound := by dsimp only [sumBound]; positivity
  have hdifferenceBound : 0 ≤ differenceBound := by dsimp only [differenceBound]; positivity
  obtain ⟨hweightPositive, hweight, hslopeNonnegative, hslope, _, _, _⟩ :=
    profile_scalar_coefficient_bounds data prescribed function scale hscale point
  have hslopeNorm : data.tangentNorm point (slopeVector data prescribed function scale hscale point) ≤
      slopeBound := by
    rw [slopeVector, data.tangentNorm_smul, abs_of_pos hweightPositive]
    exact mul_le_mul hweight hgradient (data.tangentNorm_nonneg _ _) (Real.exp_pos 1).le
  have hheightNorm : data.tangentNorm point (data.gradient (height data prescribed function scale hscale) point) ≤
      heightBound * size := by
    have hraw := profile_height_gradient_bound data prescribed function scale hscale hprescribed hfunction
    have hscaledGradient := mul_le_mul_of_nonneg_left hgradient
      (by positivity : 0 ≤ Real.exp 1 ^ 2 / 4)
    have hscaledHessian : (Real.exp 1 ^ 2 / 4) * data.tangentNorm point (data.gradient function point) * h ≤
        (Real.exp 1 ^ 2 / 4) * gradientBound * h :=
      mul_le_mul_of_nonneg_right hscaledGradient hh
    calc
      _ ≤ z + ((Real.exp 1 ^ 2 / 4) * gradientBound) * h := hraw.trans (add_le_add_right hscaledHessian z)
      _ ≤ size + ((Real.exp 1 ^ 2 / 4) * gradientBound) * size :=
        add_le_add hzsize (mul_le_mul_of_nonneg_left hhsize (by positivity))
      _ = heightBound * size := by dsimp only [heightBound]; ring
  have hsum (first second : SpatialTangent point) :
      |sumTensor data prescribed function scale hscale point first second| ≤
        (sumBound * size) * data.tangentNorm point first * data.tangentNorm point second := by
    have hhessian : |data.hessianTensor function point first second| ≤
        h * data.tangentNorm point first * data.tangentNorm point second := by
      simpa only [h, SmoothInitialData.intrinsicTensorNormSq, data.tangentNorm_eq_bundle_norm] using
        MetricContraction.apply_abs_le_sqrt_normSq (data.hessianTensor function point) first second
    have hcoefficient : tensorBound + Real.exp 1 * h ≤ sumBound * size := by
      have hconstant := mul_le_mul_of_nonneg_left hsize htensorBound
      have hlinear := mul_le_mul_of_nonneg_left hhsize (Real.exp_pos 1).le
      dsimp only [sumBound]
      nlinarith only [hconstant, hlinear]
    simp only [sumTensor, add_apply, smul_apply, smul_eq_mul]
    calc
      _ ≤ |data.secondFundamentalForm point first second| +
          |fluxWeight data prescribed function scale hscale point * data.hessianTensor function point first second| :=
        abs_add_le _ _
      _ ≤ tensorBound * data.tangentNorm point first * data.tangentNorm point second +
          Real.exp 1 * (h * data.tangentNorm point first * data.tangentNorm point second) := by
        rw [abs_mul, abs_of_pos hweightPositive]
        exact add_le_add (htensor first second)
          (mul_le_mul hweight hhessian (abs_nonneg _) (Real.exp_pos 1).le)
      _ = (tensorBound + Real.exp 1 * h) * data.tangentNorm point first * data.tangentNorm point second := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoefficient (data.tangentNorm_nonneg point first))
        (data.tangentNorm_nonneg point second)
  refine ⟨hslopeNorm, hheightNorm, hsum, ?_⟩
  intro first second
  have hderivative (vector : SpatialTangent point) :
      |mvfderiv (I := 𝓡∂ 3) (height data prescribed function scale hscale) point vector| ≤
        (heightBound * size) * data.tangentNorm point vector := by
    rw [← data.gradient_pairing]
    have hinner := abs_real_inner_le_norm (data.gradient (height data prescribed function scale hscale) point) vector
    rw [← data.tangentNorm_eq_bundle_norm, ← data.tangentNorm_eq_bundle_norm] at hinner
    exact hinner.trans (mul_le_mul_of_nonneg_right hheightNorm (data.tangentNorm_nonneg point vector))
  have hpair (vector : SpatialTangent point) :
      |data.metric.inner point (slopeVector data prescribed function scale hscale point) vector| ≤
        slopeBound * data.tangentNorm point vector := by
    have hinner := abs_real_inner_le_norm (slopeVector data prescribed function scale hscale point) vector
    rw [← data.tangentNorm_eq_bundle_norm, ← data.tangentNorm_eq_bundle_norm] at hinner
    exact hinner.trans (mul_le_mul_of_nonneg_right hslopeNorm (data.tangentNorm_nonneg point vector))
  have hproduct (a b : SpatialTangent point) :
      |mvfderiv (I := 𝓡∂ 3) (height data prescribed function scale hscale) point a *
        data.metric.inner point (slopeVector data prescribed function scale hscale point) b| ≤
        (heightBound * size) * slopeBound * data.tangentNorm point a * data.tangentNorm point b := by
    rw [abs_mul]
    have h := mul_le_mul (hderivative a) (hpair b) (abs_nonneg _)
      (mul_nonneg (mul_nonneg hheightBound (le_trans (by norm_num) hsize)) (data.tangentNorm_nonneg _ _))
    convert h using 1; ring
  simp only [differenceTensor, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  calc
    _ ≤ |sumTensor data prescribed function scale hscale point first second| +
        |profileSlope scale (height data prescribed function scale hscale point) *
          (mvfderiv (I := 𝓡∂ 3) (height data prescribed function scale hscale) point first *
            data.metric.inner point (slopeVector data prescribed function scale hscale point) second +
           mvfderiv (I := 𝓡∂ 3) (height data prescribed function scale hscale) point second *
            data.metric.inner point (slopeVector data prescribed function scale hscale point) first)| := abs_add_le _ _
    _ ≤ (sumBound * size) * data.tangentNorm point first * data.tangentNorm point second +
        scale * ((heightBound * size) * slopeBound * data.tangentNorm point first * data.tangentNorm point second +
          (heightBound * size) * slopeBound * data.tangentNorm point second * data.tangentNorm point first) := by
      rw [abs_mul, abs_of_nonneg hslopeNonnegative]
      exact add_le_add (hsum first second)
        (mul_le_mul hslope ((abs_add_le _ _).trans (add_le_add (hproduct first second) (hproduct second first)))
          (abs_nonneg _) hscale.le)
    _ = (differenceBound * size) * data.tangentNorm point first * data.tangentNorm point second := by
      dsimp only [differenceBound]
      ring

end

end JSPPenrose.IntrinsicFixedProfileSecondMap
