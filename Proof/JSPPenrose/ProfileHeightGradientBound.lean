import JSPPenrose.ProfileTensorNormBounds
import JSPPenrose.ProfileScalarCoefficientBounds
import JSPPenrose.ConformalData

/-! The actual height gradient is controlled by the prescribed gradient and the scalar Hessian. -/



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
theorem profile_height_gradient_bound
    (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) {point : M}
    (hprescribed : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    data.tangentNorm point (data.gradient (height data prescribed function scale hscale) point) ≤
      data.tangentNorm point (data.gradient prescribed point) +
        (Real.exp 1 ^ 2 / 4) * data.tangentNorm point (data.gradient function point) *
          Real.sqrt (data.intrinsicTensorNormSq (data.hessianTensor function) point) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let heightGradient := data.gradient (height data prescribed function scale hscale) point
  let hessianNorm := Real.sqrt (data.intrinsicTensorNormSq (data.hessianTensor function) point)
  let weight := fluxWeight data prescribed function scale hscale point
  let response := normSquareResponse (profileLapse scale) (height data prescribed function scale hscale point)
    (slopeNormSq data function point)
  obtain ⟨hweightPositive, hweightUpper, _, _, hresponse, _, _⟩ :=
    profile_scalar_coefficient_bounds data prescribed function scale hscale point
  have hweight : 0 ≤ weight := hweightPositive.le
  have hinverse : 0 ≤ response⁻¹ := inv_nonneg.mpr (by linarith only [hresponse])
  have hinverseUpper : response⁻¹ ≤ (4 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) hresponse
  have hweightSquare : weight ^ 2 ≤ Real.exp 1 ^ 2 :=
    (sq_le_sq₀ hweight (Real.exp_pos 1).le).mpr hweightUpper
  have hheightPair : data.tangentNorm point heightGradient ^ 2 ≤
      (data.tangentNorm point (data.gradient prescribed point) +
        (Real.exp 1 ^ 2 / 4) * data.tangentNorm point (data.gradient function point) * hessianNorm) *
          data.tangentNorm point heightGradient := by
    have hderivative := height_differential_of_two data prescribed function scale hscale
      hprescribed hfunction heightGradient
    rw [← data.gradient_pairing, ← data.tangentNorm_sq] at hderivative
    have hvalue : |mvfderiv (I := 𝓡∂ 3) prescribed point heightGradient| ≤
        data.tangentNorm point (data.gradient prescribed point) * data.tangentNorm point heightGradient := by
      rw [← data.gradient_pairing, data.tangentNorm_eq_bundle_norm, data.tangentNorm_eq_bundle_norm]
      exact abs_real_inner_le_norm (data.gradient prescribed point) heightGradient
    have hhessian : |data.hessianTensor function point heightGradient (data.gradient function point)| ≤
        hessianNorm * data.tangentNorm point heightGradient * data.tangentNorm point (data.gradient function point) := by
      simpa only [hessianNorm, SmoothInitialData.intrinsicTensorNormSq,
        data.tangentNorm_eq_bundle_norm] using
        MetricContraction.apply_abs_le_sqrt_normSq (data.hessianTensor function point)
          heightGradient (data.gradient function point)
    have hraw : |4 * mvfderiv (I := 𝓡∂ 3) prescribed point heightGradient -
        weight ^ 2 * data.hessianTensor function point heightGradient (data.gradient function point)| ≤
        4 * (data.tangentNorm point (data.gradient prescribed point) * data.tangentNorm point heightGradient) +
          Real.exp 1 ^ 2 * (hessianNorm * data.tangentNorm point heightGradient *
            data.tangentNorm point (data.gradient function point)) := by
      apply (abs_sub _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg weight)]
      norm_num only [Nat.abs_ofNat]
      exact add_le_add (mul_le_mul_of_nonneg_left hvalue (by norm_num))
        (mul_le_mul hweightSquare hhessian (abs_nonneg _) (sq_nonneg _))
    calc
      _ = |response⁻¹ * (4 * mvfderiv (I := 𝓡∂ 3) prescribed point heightGradient -
          weight ^ 2 * data.hessianTensor function point heightGradient (data.gradient function point))| := by
        rw [← hderivative, abs_of_nonneg (sq_nonneg _)]
      _ ≤ (4 : ℝ)⁻¹ *
          (4 * (data.tangentNorm point (data.gradient prescribed point) * data.tangentNorm point heightGradient) +
            Real.exp 1 ^ 2 * (hessianNorm * data.tangentNorm point heightGradient *
              data.tangentNorm point (data.gradient function point))) := by
        rw [abs_mul, abs_of_nonneg hinverse]
        exact mul_le_mul hinverseUpper hraw (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  by_cases hzero : data.tangentNorm point heightGradient = 0
  · rw [hzero]
    exact add_nonneg (data.tangentNorm_nonneg _ _)
      (mul_nonneg (mul_nonneg (by positivity) (data.tangentNorm_nonneg _ _)) (Real.sqrt_nonneg _))
  · apply (mul_le_mul_iff_left₀ (lt_of_le_of_ne (data.tangentNorm_nonneg point heightGradient) (Ne.symm hzero))).mp
    simpa only [pow_two] using hheightPair

end

end JSPPenrose.IntrinsicFixedProfileSecondMap
