import JSPPenrose.UniformProfileConformalWeight
import JSPPenrose.ProfileDriftBound
import JSPPenrose.WithinPrincipalBounds

/-! Compact scalar parameters give common bounds for the actual weighted tensor. -/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.IntrinsicFixedProfileSecondMap

noncomputable section
set_option maxHeartbeats 1900000

open Bundle Manifold Metric Set
open CoupledWarp
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem principalTensor_lower_univ (data : SmoothInitialData M) (Z F : M → ℝ)
    (n : ℝ) (hn : 0 < n) (x : M) (v : SpatialTangent x) :
    axialWeight data Z F n hn x * data.tangentNorm x v ^ 2 ≤ principalTensor data Z F n hn x v v := by
  have hx : x ∈ interior (univ : Set M) := by simp
  have h := IntrinsicFixedProfileWithin.principalTensor_lower data univ Z F n hn x v
  rw [IntrinsicFixedProfileWithin.principalTensor_eq_of_mem_interior data univ Z F n hn hx,
    (IntrinsicFixedProfileWithin.fields_eq_of_mem_interior data univ Z F n hn hx).2.2.1] at h
  exact h

theorem exists_uniform_weighted_principal_bounds
    (scale : ℝ) (hscale : 0 < scale) (valueBound gradientBound : ℝ) :
    ∃ upper > (0 : ℝ), ∃ lower > (0 : ℝ),
      ∀ (data : SmoothInitialData M) (prescribed function : M → ℝ) (point : M),
      |prescribed point| ≤ valueBound →
      data.tangentNorm point (data.gradient function point) ≤ gradientBound →
      (∀ first second : SpatialTangent point,
        |4 * conformalWeight data prescribed function scale hscale point *
          principalTensor data prescribed function scale hscale point first second| ≤
          upper * data.tangentNorm point first * data.tangentNorm point second) ∧
      (∀ vector : SpatialTangent point,
        lower * data.tangentNorm point vector ^ 2 ≤
          4 * conformalWeight data prescribed function scale hscale point *
            principalTensor data prescribed function scale hscale point vector vector) := by
  let height : ℝ × ℝ → ℝ := profileHeight scale hscale
  let lapse : ℝ × ℝ → ℝ := fun pair => profileLapse scale (height pair)
  let denominator : ℝ × ℝ → ℝ := fun pair => 1 + lapse pair ^ 2 * pair.2 ^ 2
  let response : ℝ × ℝ → ℝ := fun pair => normSquareResponse (profileLapse scale) (height pair) (pair.2 ^ 2)
  let weight : ℝ × ℝ → ℝ := fun pair => 4 * (Real.exp (2 * height pair) * lapse pair *
    Real.sqrt (denominator pair)) * (4 / (denominator pair * response pair))
  have hheight : Continuous height := (profileHeight_contDiff scale hscale).continuous
  have hlapse : Continuous lapse := (profileLapse_contDiff scale).continuous.comp hheight
  have hdenominator : Continuous denominator :=
    continuous_const.add ((hlapse.pow 2).mul (continuous_snd.pow 2))
  have hdenominatorPos (pair : ℝ × ℝ) : 0 < denominator pair := by
    dsimp only [denominator]
    positivity
  have hresponsePos (pair : ℝ × ℝ) : 0 < response pair :=
    normSquareResponse_pos (profileLapse scale) (profileLapse_pos scale)
      (profileLapse_monotone hscale.le) _ _ (sq_nonneg _)
  have hresponse : Continuous response := by
    simp only [response, normSquareResponse, logarithmicSlope_profileLapse]
    exact (continuous_const.add (((profileSlope_contDiff scale).continuous.comp hheight).mul
        (continuous_const.sub (hdenominator.inv₀ (fun pair => (hdenominatorPos pair).ne')))))
  have hweight : Continuous weight :=
    (continuous_const.mul (((Real.continuous_exp.comp (continuous_const.mul hheight)).mul hlapse).mul hdenominator.sqrt)).mul
      (continuous_const.div (hdenominator.mul hresponse)
        (fun pair => mul_ne_zero (hdenominatorPos pair).ne' (hresponsePos pair).ne'))
  have hweightPos (pair : ℝ × ℝ) : 0 < weight pair := by
    dsimp only [weight]
    exact mul_pos (mul_pos (by norm_num)
      (mul_pos (mul_pos (Real.exp_pos _) (profileLapse_pos scale _))
        (Real.sqrt_pos.mpr (hdenominatorPos pair))))
      (div_pos (by norm_num) (mul_pos (hdenominatorPos pair) (hresponsePos pair)))
  obtain ⟨lower, hlower, hminimal⟩ :=
    ((isCompact_Icc (a := -valueBound) (b := valueBound)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := gradientBound))).exists_forall_le'
      hweight.continuousOn (fun pair _ => hweightPos pair)
  obtain ⟨upperWeight, hupperWeight, hupper⟩ :=
    exists_uniform_conformalWeight_bound (M := M) scale hscale valueBound gradientBound
  refine ⟨4 * upperWeight, by positivity, lower, hlower, ?_⟩
  intro data prescribed function point hvalue hgradient
  let slope := data.tangentNorm point (data.gradient function point)
  have hsquare : slope ^ 2 = slopeNormSq data function point := data.tangentNorm_sq point _
  have hroot : Real.sqrt (slopeNormSq data function point) = slope := by
    rw [← hsquare, Real.sqrt_sq (data.tangentNorm_nonneg point _)]
  have hlowerActual : lower ≤ 4 * conformalWeight data prescribed function scale hscale point *
      axialWeight data prescribed function scale hscale point := by
    have h := hminimal (prescribed point, slope) ⟨abs_le.mp hvalue, data.tangentNorm_nonneg point _, hgradient⟩
    simpa only [weight, height, lapse, denominator, response, conformalWeight, axialWeight,
      normSquareAxialCoefficient, IntrinsicFixedProfileSecondMap.height,
      IntrinsicFixedProfileSecondMap.denominator, hroot, hsquare] using h
  have hupperActual := hupper data prescribed function point hvalue hgradient
  have hweightActual := (conformalWeight_pos data prescribed function scale hscale point).le
  constructor
  · intro first second
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hweightActual)]
    calc
      _ ≤ (4 * conformalWeight data prescribed function scale hscale point) *
          (data.tangentNorm point first * data.tangentNorm point second) :=
        mul_le_mul_of_nonneg_left (principalTensor_bound data prescribed function scale hscale point first second)
          (mul_nonneg (by norm_num) hweightActual)
      _ ≤ (4 * upperWeight) * data.tangentNorm point first * data.tangentNorm point second := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hupperActual (by norm_num : (0 : ℝ) ≤ 4))
          (mul_nonneg (data.tangentNorm_nonneg point first) (data.tangentNorm_nonneg point second))
        simpa only [mul_assoc] using h
  · intro vector
    calc
      _ ≤ (4 * conformalWeight data prescribed function scale hscale point *
          axialWeight data prescribed function scale hscale point) * data.tangentNorm point vector ^ 2 :=
        mul_le_mul_of_nonneg_right hlowerActual (sq_nonneg _)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left
          (principalTensor_lower_univ data prescribed function scale hscale point vector)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hweightActual)
        simpa only [mul_assoc] using h

end

end JSPPenrose.IntrinsicFixedProfileSecondMap
