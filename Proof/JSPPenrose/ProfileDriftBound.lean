import JSPPenrose.UniformProfileConformalWeight
import JSPPenrose.ProfileScalarCoefficientBounds
import JSPPenrose.ConformalData

/-! The actual second-map drift has a common bound from the first gradient. -/



set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.IntrinsicFixedProfileSecondMap

noncomputable section
set_option maxHeartbeats 1400000

open Bundle Manifold CoupledWarp
open scoped ContDiff Manifold RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
theorem principalTensor_eq_inner (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) (first second : SpatialTangent point) :
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    principalTensor data prescribed function scale hscale point first second =
      inner ℝ first (coupledPrincipal (profileLapse scale)
        (height data prescribed function scale hscale point) (data.gradient function point) second) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hnorm : ‖data.gradient function point‖ ^ 2 = slopeNormSq data function point := by
    calc
      _ = data.tangentNorm point (data.gradient function point) ^ 2 :=
        congrArg (fun value : ℝ => value ^ 2) (data.tangentNorm_eq_bundle_norm point _).symm
      _ = _ := data.tangentNorm_sq point _
  rw [principalTensor_apply, ← data.gradient_pairing, ← data.gradient_pairing]
  change inner ℝ first second - correction data prescribed function scale hscale point *
    inner ℝ (data.gradient function point) first * inner ℝ (data.gradient function point) second = _
  simp only [coupledPrincipal, sub_apply,
    ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, inner_sub_right, real_inner_smul_right, normalizedSlope,
    CoupledWarp.fluxWeight, heightDenominator, heightResponse, heightFraction, hnorm,
    correction, normSquareFluxWeight, normSquareResponse, logarithmicSlope_profileLapse,
    real_inner_smul_left]
  rw [real_inner_comm first (data.gradient function point)]
  ring

omit [T2Space M] in
theorem principalTensor_bound (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) (first second : SpatialTangent point) :
    |principalTensor data prescribed function scale hscale point first second| ≤
      data.tangentNorm point first * data.tangentNorm point second := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  rw [principalTensor_eq_inner, data.tangentNorm_eq_bundle_norm, data.tangentNorm_eq_bundle_norm]
  apply (abs_real_inner_le_norm _ _).trans
  exact mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.le_opNorm _ _).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (coupledPrincipal_norm_le_one (profileLapse scale) (profileLapse_pos scale)
          (profileLapse_monotone hscale.le) _ _) (norm_nonneg second))) (norm_nonneg first)

omit [T2Space M] in
theorem tensorDrift_norm_bound (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) (tensorBound : ℝ)
    (htensorBound : 0 ≤ tensorBound)
    (htensor : ∀ first second : SpatialTangent point,
      |data.secondFundamentalForm point first second| ≤
        tensorBound * data.tangentNorm point first * data.tangentNorm point second) :
    data.tangentNorm point (tensorDrift data prescribed function scale hscale point) ≤
      tensorBound * data.tangentNorm point (slopeVector data prescribed function scale hscale point) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let first := MetricContraction.raiseIndex (data.secondFundamentalForm point)
    (slopeVector data prescribed function scale hscale point)
  have hfirst : ‖first‖ ≤ tensorBound *
      data.tangentNorm point (slopeVector data prescribed function scale hscale point) := by
    have hpair : inner ℝ first first =
        data.secondFundamentalForm point (slopeVector data prescribed function scale hscale point) first :=
      MetricContraction.raiseIndex_inner _ _ _
    have hbound := htensor (slopeVector data prescribed function scale hscale point) first
    rw [← hpair, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _),
      data.tangentNorm_eq_bundle_norm point first] at hbound
    by_cases hzero : first = 0
    · rw [hzero, norm_zero]
      exact mul_nonneg htensorBound (data.tangentNorm_nonneg _ _)
    · apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hzero)).mp
      simpa only [pow_two] using hbound
  let second := tensorDrift data prescribed function scale hscale point
  have hpair : inner ℝ second second =
      principalTensor data prescribed function scale hscale point first second :=
    MetricContraction.raiseIndex_inner _ _ _
  have hbound := principalTensor_bound data prescribed function scale hscale point first second
  rw [← hpair, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _),
    data.tangentNorm_eq_bundle_norm, data.tangentNorm_eq_bundle_norm] at hbound
  have hsecond : ‖second‖ ≤ ‖first‖ := by
    by_cases hzero : second = 0
    · rw [hzero, norm_zero]
      exact norm_nonneg _
    · apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hzero)).mp
      simpa only [pow_two] using hbound
  rw [data.tangentNorm_eq_bundle_norm]
  exact hsecond.trans hfirst

omit [T2Space M] in
theorem exists_uniform_vectorLoad_bound (scale : ℝ) (hscale : 0 < scale)
    (valueBound gradientBound tensorBound : ℝ)
    (hgradientBound : 0 ≤ gradientBound) (htensorBound : 0 ≤ tensorBound) :
    ∃ bound ≥ (0 : ℝ), ∀ (data : SmoothInitialData M) (prescribed function : M → ℝ)
      (homotopy : ℝ), 0 ≤ homotopy → ∀ point : M,
      |prescribed point| ≤ valueBound →
      data.tangentNorm point (data.gradient function point) ≤ gradientBound →
      (∀ first second : SpatialTangent point,
        |data.secondFundamentalForm point first second| ≤
          tensorBound * data.tangentNorm point first * data.tangentNorm point second) →
      data.tangentNorm point (vectorLoad data prescribed function scale hscale homotopy point) ≤ bound := by
  obtain ⟨weightBound, hweightBound, hweight⟩ :=
    exists_uniform_conformalWeight_bound (M := M) scale hscale valueBound gradientBound
  let bound := weightBound * (tensorBound * (Real.exp 1 * gradientBound))
  refine ⟨bound, by dsimp only [bound]; positivity, ?_⟩
  intro data prescribed function homotopy hhomotopy point hvalue hgradient htensor
  have hparameter : 0 ≤ max (1 - homotopy) 0 ∧ max (1 - homotopy) 0 ≤ 1 :=
    ⟨le_max_right _ _, max_le (by linarith only [hhomotopy]) (by norm_num)⟩
  have hfields := profile_scalar_coefficient_bounds data prescribed function scale hscale point
  have hslope : data.tangentNorm point (slopeVector data prescribed function scale hscale point) ≤
      Real.exp 1 * gradientBound := by
    rw [slopeVector, data.tangentNorm_smul, abs_of_pos hfields.1]
    exact mul_le_mul hfields.2.1 hgradient (data.tangentNorm_nonneg _ _) (Real.exp_pos 1).le
  have hdrift := (tensorDrift_norm_bound data prescribed function scale hscale point tensorBound
    htensorBound htensor).trans (mul_le_mul_of_nonneg_left hslope htensorBound)
  have hfactor : max (1 - homotopy) 0 * conformalWeight data prescribed function scale hscale point ≤
      weightBound := by
    calc
      _ ≤ 1 * conformalWeight data prescribed function scale hscale point :=
        mul_le_mul_of_nonneg_right hparameter.2 (conformalWeight_pos data prescribed function scale hscale point).le
      _ ≤ _ := by simpa only [one_mul] using hweight data prescribed function point hvalue hgradient
  rw [vectorLoad, data.tangentNorm_smul, abs_of_nonneg
    (mul_nonneg hparameter.1 (conformalWeight_pos data prescribed function scale hscale point).le)]
  exact mul_le_mul hfactor hdrift (data.tangentNorm_nonneg _ _) hweightBound.le

end

end JSPPenrose.IntrinsicFixedProfileSecondMap
