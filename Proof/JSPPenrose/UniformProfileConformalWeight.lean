import FrozenWithinSource
import Mathlib.Topology.Order.Compact

/-! Common value and slope bounds control the actual conformal profile weight. -/



namespace JSPPenrose.CoupledWarp

noncomputable section
set_option maxHeartbeats 1400000

open Metric Set
open scoped Topology

theorem exists_uniform_profile_conformal_weight_bound
    (scale : ℝ) (hscale : 0 < scale) (valueBound slopeBound : ℝ) :
    ∃ bound > (0 : ℝ), ∀ value slope : ℝ,
      |value| ≤ valueBound → 0 ≤ slope → slope ≤ slopeBound →
      Real.exp (2 * profileHeight scale hscale (value, slope)) *
        profileLapse scale (profileHeight scale hscale (value, slope)) *
          Real.sqrt (1 + profileLapse scale (profileHeight scale hscale (value, slope)) ^ 2 *
            slope ^ 2) ≤ bound := by
  let height : ℝ × ℝ → ℝ := profileHeight scale hscale
  let weight : ℝ × ℝ → ℝ := fun pair =>
    Real.exp (2 * height pair) * profileLapse scale (height pair) *
      Real.sqrt (1 + profileLapse scale (height pair) ^ 2 * pair.2 ^ 2)
  have hheight : Continuous height := (profileHeight_contDiff scale hscale).continuous
  have hlapse : Continuous (fun pair => profileLapse scale (height pair)) :=
    (profileLapse_contDiff scale).continuous.comp hheight
  have hweight : Continuous weight :=
    ((Real.continuous_exp.comp (continuous_const.mul hheight)).mul hlapse).mul
      (continuous_const.add ((hlapse.pow 2).mul (continuous_snd.pow 2))).sqrt
  obtain ⟨bound, hbound⟩ :=
    ((isCompact_Icc (a := -valueBound) (b := valueBound)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := slopeBound))).exists_bound_of_continuousOn
      hweight.continuousOn
  refine ⟨max 0 bound + 1, by positivity, ?_⟩
  intro value slope hvalue hnonnegative hslope
  have hpoint : (value, slope) ∈ Icc (-valueBound) valueBound ×ˢ Icc (0 : ℝ) slopeBound :=
    ⟨abs_le.mp hvalue, hnonnegative, hslope⟩
  exact (le_abs_self (weight (value, slope))).trans
    ((hbound (value, slope) hpoint).trans ((le_max_right 0 bound).trans (by linarith)))

end

end JSPPenrose.CoupledWarp

namespace JSPPenrose.IntrinsicFixedProfileSecondMap

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
theorem exists_uniform_conformalWeight_bound
    (scale : ℝ) (hscale : 0 < scale) (valueBound slopeBound : ℝ) :
    ∃ bound > (0 : ℝ), ∀ (data : SmoothInitialData M) (prescribed function : M → ℝ)
      (point : M), |prescribed point| ≤ valueBound →
      data.tangentNorm point (data.gradient function point) ≤ slopeBound →
      conformalWeight data prescribed function scale hscale point ≤ bound := by
  obtain ⟨bound, hpositive, hbound⟩ :=
    CoupledWarp.exists_uniform_profile_conformal_weight_bound scale hscale valueBound slopeBound
  refine ⟨bound, hpositive, ?_⟩
  intro data prescribed function point hvalue hslope
  have hsquare : data.tangentNorm point (data.gradient function point) ^ 2 =
      slopeNormSq data function point := data.tangentNorm_sq point (data.gradient function point)
  have hroot : Real.sqrt (slopeNormSq data function point) =
      data.tangentNorm point (data.gradient function point) := by
    rw [← hsquare, Real.sqrt_sq (data.tangentNorm_nonneg point _)]
  have h := hbound (prescribed point) (data.tangentNorm point (data.gradient function point))
    hvalue (data.tangentNorm_nonneg point _) hslope
  simpa only [conformalWeight, height, denominator, hroot, hsquare] using h

end

end JSPPenrose.IntrinsicFixedProfileSecondMap
