import JSPPenrose.ProfileQuadraticGrowth
import JSPPenrose.UniformProfileConformalWeight

/-! The original second-map source has uniform natural growth on bounded first-jet ranges. -/



set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.IntrinsicFixedProfileSecondMap

noncomputable section
set_option maxHeartbeats 1400000

open Bundle Manifold Set
open CoupledWarp
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
private theorem exists_uniform_penalty_bound
    (scale : ℝ) (hscale : 0 < scale) (valueBound gradientBound epsilon : ℝ)
    (penalty : ℝ → ℝ) (hpenalty : Continuous penalty) :
    ∃ bound > (0 : ℝ), ∀ (data : SmoothInitialData M) (prescribed function : M → ℝ) (point : M),
      |prescribed point| ≤ valueBound →
      data.tangentNorm point (data.gradient function point) ≤ gradientBound →
      |penalty (scale * (height data prescribed function scale hscale point + epsilon))| ≤ bound := by
  let expression : ℝ × ℝ → ℝ := fun pair =>
    penalty (scale * (profileHeight scale hscale pair + epsilon))
  have hcontinuous : Continuous expression :=
    hpenalty.comp (continuous_const.mul ((profileHeight_contDiff scale hscale).continuous.add continuous_const))
  obtain ⟨bound, hbound⟩ := ((isCompact_Icc (a := -valueBound) (b := valueBound)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := gradientBound))).exists_bound_of_continuousOn hcontinuous.continuousOn
  refine ⟨max 0 bound + 1, by positivity, ?_⟩
  intro data prescribed function point hvalue hgradient
  have hsquare : data.tangentNorm point (data.gradient function point) ^ 2 = slopeNormSq data function point :=
    data.tangentNorm_sq point (data.gradient function point)
  have hroot : Real.sqrt (slopeNormSq data function point) = data.tangentNorm point (data.gradient function point) := by
    rw [← hsquare, Real.sqrt_sq (data.tangentNorm_nonneg point _)]
  have h := (hbound (prescribed point, data.tangentNorm point (data.gradient function point))
    ⟨abs_le.mp hvalue, data.tangentNorm_nonneg point _, hgradient⟩).trans
      ((le_max_right 0 bound).trans (by linarith : max 0 bound ≤ max 0 bound + 1))
  simpa only [expression, Real.norm_eq_abs, height, hroot] using h

omit [T2Space M] in
theorem exists_uniform_scalarLoad_natural_growth
    (scale : ℝ) (hscale : 0 < scale)
    (valueBound gradientBound tensorBound sourceBound zeroBound oneBound : ℝ)
    (hgradientBound : 0 ≤ gradientBound) (htensorBound : 0 ≤ tensorBound)
    (hsourceBound : 0 ≤ sourceBound) (hzeroBound : 0 ≤ zeroBound) (honeBound : 0 ≤ oneBound)
    (delta capillarity epsilon penaltySize : ℝ) (penalty : ℝ → ℝ) (hpenalty : Continuous penalty) :
    ∃ bound ≥ (0 : ℝ), ∀ (data : SmoothInitialData M) (prescribed function : M → ℝ)
      (homotopy : ℝ) (sourceWeight penaltyZero penaltyOne : M → ℝ) (point : M),
      0 ≤ homotopy → homotopy ≤ 4 →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed point →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point →
      |prescribed point| ≤ valueBound →
      data.tangentNorm point (data.gradient function point) ≤ gradientBound →
      (∀ first second : SpatialTangent point,
        |data.secondFundamentalForm point first second| ≤
          tensorBound * data.tangentNorm point first * data.tangentNorm point second) →
      |sourceWeight point| ≤ sourceBound → |penaltyZero point| ≤ zeroBound → |penaltyOne point| ≤ oneBound →
      |scalarLoad data prescribed function scale hscale homotopy delta capillarity epsilon penaltySize
        sourceWeight penaltyZero penaltyOne penalty point| ≤
        bound * (1 + data.tangentNorm point (data.gradient prescribed point) ^ 2 +
          data.intrinsicTensorNormSq (data.hessianTensor function) point) := by
  obtain ⟨quadraticBound, hquadraticBound, hquadratic⟩ := exists_uniform_profile_quadratic_growth (M := M)
    scale hscale gradientBound tensorBound hgradientBound htensorBound
  obtain ⟨weightBound, hweightBound, hweight⟩ :=
    exists_uniform_conformalWeight_bound (M := M) scale hscale valueBound gradientBound
  obtain ⟨penaltyBound, hpenaltyBound, hpenaltyValue⟩ :=
    exists_uniform_penalty_bound (M := M) scale hscale valueBound gradientBound epsilon penalty hpenalty
  let lowerOrderBound := sourceBound + |delta * capillarity| * Real.exp 1 * gradientBound ^ 2 +
    penaltyBound * |penaltySize| * (zeroBound + oneBound)
  let bound := weightBound * (|delta| * quadraticBound + lowerOrderBound)
  have hlowerOrder : 0 ≤ lowerOrderBound := by dsimp only [lowerOrderBound]; positivity
  have hbound : 0 ≤ bound := by dsimp only [bound]; positivity
  refine ⟨bound, hbound, ?_⟩
  intro data prescribed function homotopy sourceWeight penaltyZero penaltyOne point
    hhomotopy hhomotopyUpper hprescribed hfunction hvalue hgradient htensor hsource hzero hone
  let energy := 1 + data.tangentNorm point (data.gradient prescribed point) ^ 2 +
    data.intrinsicTensorNormSq (data.hessianTensor function) point
  have henergy : 1 ≤ energy := by
    dsimp only [energy]
    linarith only [sq_nonneg (data.tangentNorm point (data.gradient prescribed point)),
      data.intrinsicTensorNormSq_nonneg (data.hessianTensor function) point]
  have hquadraticValue := hquadratic data prescribed function point hprescribed hfunction hgradient htensor
  have hflux := (profile_scalar_coefficient_bounds data prescribed function scale hscale point).2.1
  have hgradientSq : slopeNormSq data function point ≤ gradientBound ^ 2 := by
    change data.metric.inner point (data.gradient function point) (data.gradient function point) ≤ gradientBound ^ 2
    rw [← data.tangentNorm_sq]
    exact (sq_le_sq₀ (data.tangentNorm_nonneg _ _) hgradientBound).mpr hgradient
  have hcapillary : |delta * capillarity * profileLapse scale (height data prescribed function scale hscale point) *
      slopeNormSq data function point / Real.sqrt (denominator data prescribed function scale hscale point)| ≤
      |delta * capillarity| * Real.exp 1 * gradientBound ^ 2 := by
    have hequal : delta * capillarity * profileLapse scale (height data prescribed function scale hscale point) *
        slopeNormSq data function point / Real.sqrt (denominator data prescribed function scale hscale point) =
        (delta * capillarity) * fluxWeight data prescribed function scale hscale point * slopeNormSq data function point := by
      simp only [fluxWeight,normSquareFluxWeight,denominator]
      ring
    rw [hequal, abs_mul, abs_mul, abs_of_nonneg (slopeNormSq_nonneg data function point),
      abs_of_pos (profile_scalar_coefficient_bounds data prescribed function scale hscale point).1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hflux (abs_nonneg _)) hgradientSq
      (slopeNormSq_nonneg data function point) (by positivity)
  have hdenominator : 1 ≤ denominator data prescribed function scale hscale point := by
    dsimp only [denominator]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (slopeNormSq_nonneg data function point))
  have hfraction : |1 - (denominator data prescribed function scale hscale point)⁻¹| ≤ 1 := by
    have hnonnegative : 0 ≤ 1 - (denominator data prescribed function scale hscale point)⁻¹ :=
      sub_nonneg.mpr ((inv_le_one₀ (denominator_pos data prescribed function scale hscale point)).mpr hdenominator)
    rw [abs_of_nonneg hnonnegative]
    exact sub_le_self _ (inv_nonneg.mpr (denominator_pos data prescribed function scale hscale point).le)
  have hpenaltyFactor : |penaltyZero point + (1 - (denominator data prescribed function scale hscale point)⁻¹) *
      penaltyOne point| ≤ zeroBound + oneBound := by
    apply (abs_add_le _ _).trans
    apply add_le_add hzero
    simpa only [one_mul] using abs_le_mul_of_abs_le hfraction hone
  have hpenaltyTerm : |penalty (scale * (height data prescribed function scale hscale point + epsilon)) * penaltySize *
      (penaltyZero point + (1 - (denominator data prescribed function scale hscale point)⁻¹) * penaltyOne point)| ≤
      penaltyBound * |penaltySize| * (zeroBound + oneBound) := by
    apply abs_le_mul_of_abs_le _ hpenaltyFactor
    exact abs_le_mul_of_abs_le (hpenaltyValue data prescribed function point hvalue hgradient) (le_refl _)
  have hinner : |delta * quadratic data prescribed function scale hscale point + sourceWeight point +
      delta * capillarity * profileLapse scale (height data prescribed function scale hscale point) *
        slopeNormSq data function point / Real.sqrt (denominator data prescribed function scale hscale point) -
      penalty (scale * (height data prescribed function scale hscale point + epsilon)) * penaltySize *
        (penaltyZero point + (1 - (denominator data prescribed function scale hscale point)⁻¹) * penaltyOne point)| ≤
      (|delta| * quadraticBound + lowerOrderBound) * energy := by
    have hfirst : |delta * quadratic data prescribed function scale hscale point| ≤
        |delta| * (quadraticBound * energy) :=
      abs_le_mul_of_abs_le (le_refl |delta|) hquadraticValue
    have hsum := (abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add hfirst hsource)) hcapillary)) hpenaltyTerm)
    have hlowerScaled := mul_le_mul_of_nonneg_left henergy hlowerOrder
    dsimp only [lowerOrderBound] at hlowerScaled
    dsimp only [lowerOrderBound]
    nlinarith only [hsum, hlowerScaled]
  have hprefactor : |min 1 (4 - homotopy) * conformalWeight data prescribed function scale hscale point| ≤ weightBound := by
    have hnonnegative : 0 ≤ min 1 (4 - homotopy) :=
      le_min (by norm_num) (by linarith only [hhomotopyUpper])
    rw [abs_mul, abs_of_nonneg hnonnegative,
      abs_of_pos (conformalWeight_pos data prescribed function scale hscale point)]
    simpa only [one_mul] using mul_le_mul (min_le_left 1 (4 - homotopy))
      (hweight data prescribed function point hvalue hgradient)
      (conformalWeight_pos data prescribed function scale hscale point).le (by norm_num : (0 : ℝ) ≤ 1)
  have hfinal := abs_le_mul_of_abs_le hprefactor hinner
  change |(min 1 (4 - homotopy) * conformalWeight data prescribed function scale hscale point) * _| ≤ bound * energy
  dsimp only [bound]
  convert hfinal using 1; ring

end

end JSPPenrose.IntrinsicFixedProfileSecondMap
