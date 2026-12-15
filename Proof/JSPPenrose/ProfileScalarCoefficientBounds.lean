import FrozenWithinSource
import JSPPenrose.CoupledPrincipalBounds

/-! Global scalar coefficient bounds for the actual profile formulas. -/



set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.IntrinsicFixedProfileSecondMap

noncomputable section
set_option maxHeartbeats 1400000

open Bundle Manifold
open CoupledWarp
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
theorem profile_scalar_coefficient_bounds
    (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (point : M) :
    0 < fluxWeight data prescribed function scale hscale point ∧
      fluxWeight data prescribed function scale hscale point ≤ Real.exp 1 ∧
      0 ≤ profileSlope scale (height data prescribed function scale hscale point) ∧
      profileSlope scale (height data prescribed function scale hscale point) ≤ scale ∧
      4 ≤ normSquareResponse (profileLapse scale) (height data prescribed function scale hscale point)
        (slopeNormSq data function point) ∧
      0 ≤ correction data prescribed function scale hscale point ∧
      correction data prescribed function scale hscale point ≤ ((scale + 4) / 4) * Real.exp 1 ^ 2 := by
  let response := normSquareResponse (profileLapse scale) (height data prescribed function scale hscale point)
    (slopeNormSq data function point)
  have hdenominator : 1 ≤ denominator data prescribed function scale hscale point := by
    dsimp only [denominator]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (slopeNormSq_nonneg data function point))
  have hsqrt : 1 ≤ Real.sqrt (denominator data prescribed function scale hscale point) :=
    Real.le_sqrt_of_sq_le (by simpa only [one_pow] using hdenominator)
  have hfluxPositive : 0 < fluxWeight data prescribed function scale hscale point :=
    div_pos (profileLapse_pos scale _)
      (Real.sqrt_pos.mpr (denominator_pos data prescribed function scale hscale point))
  have hflux : fluxWeight data prescribed function scale hscale point ≤ Real.exp 1 :=
    (div_le_self (profileLapse_pos scale _).le hsqrt).trans (profileLapse_le_exp_one hscale _)
  have hslope := profileSlope_bounds hscale.le (height data prescribed function scale hscale point)
  have hfraction : 0 ≤ 1 - (denominator data prescribed function scale hscale point)⁻¹ :=
    sub_nonneg.mpr ((inv_le_one₀ (denominator_pos data prescribed function scale hscale point)).mpr hdenominator)
  have hresponse : 4 ≤ response := by
    dsimp only [response, normSquareResponse]
    rw [logarithmicSlope_profileLapse]
    exact le_add_of_nonneg_right (mul_nonneg hslope.1 hfraction)
  have hresponsePositive : 0 < response := lt_of_lt_of_le (by norm_num) hresponse
  have hquotient : (profileSlope scale (height data prescribed function scale hscale point) + 4) / response ≤
      (scale + 4) / 4 :=
    div_le_div₀ (by linarith only [hscale]) (add_le_add_left hslope.2 4) (by norm_num) hresponse
  have hquotientNonnegative : 0 ≤
      (profileSlope scale (height data prescribed function scale hscale point) + 4) / response :=
    div_nonneg (by linarith only [hslope.1]) hresponsePositive.le
  have hfluxSquare : fluxWeight data prescribed function scale hscale point ^ 2 ≤ Real.exp 1 ^ 2 :=
    (sq_le_sq₀ hfluxPositive.le (Real.exp_pos 1).le).mpr hflux
  refine ⟨hfluxPositive, hflux, hslope.1, hslope.2, hresponse, ?_, ?_⟩
  · exact mul_nonneg hquotientNonnegative (sq_nonneg _)
  · exact mul_le_mul hquotient hfluxSquare (sq_nonneg _) (by positivity)

end

end JSPPenrose.IntrinsicFixedProfileSecondMap
