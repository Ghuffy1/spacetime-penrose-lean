module

public import ProfileEstimates.FiniteJetScalarCutoff
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section

namespace JSPPenrose.FixedProfileJet

open CoupledWarp Filter Set
open scoped Topology

/-- Exact criterion for strict profile height in terms of the prescribed
value, squared first slope, and lapse at the proposed floor. -/
theorem lt_height_iff_at_floor (inverseMetric : CovariantTensor) (scale : ℝ)
    (hscale : 0 < scale) (j : Input) (floor : ℝ) :
    floor < height inverseMetric scale hscale j ↔
      1 + profileLapse scale floor ^ 2 * slopeNormSq inverseMetric j <
        Real.exp (8 * (j.1 - floor)) := by
  have hq : 0 ≤ slopeNormSq inverseMetric j := le_max_left _ _
  have hm := heightResidual_strictMono (profileLapse scale) (fun t => (profileLapse_pos scale t).le)
    (profileLapse_monotone hscale.le) hq
  rw [← hm.lt_iff_lt, height_eq_residual]
  change floor + Real.log (1 + profileLapse scale floor ^ 2 * slopeNormSq inverseMetric j) / 8 <
    j.1 ↔ _
  rw [← Real.log_lt_iff_lt_exp (by positivity)]
  constructor <;> intro hh <;> linarith only [hh]

/-- On zero Dirichlet spheres, the radial gradient estimate yields a fixed
strict margin above the floor at every point for all sufficiently large
radii. The outer radius is chosen before the metric and the finite jet. -/
theorem eventually_outer_height_margin (scale epsilon C γ τ : ℝ)
    (hscale : 0 < scale) (hepsilon : 0 < epsilon) (hγ : -1 < γ) (hτ : 0 < τ) :
    ∀ᶠ R : ℝ in atTop, ∀ (inverseMetric : CovariantTensor) (j : Input),
      j.1 = 0 →
      Real.sqrt (slopeNormSq inverseMetric j) ≤ C * R ^ (-(1 + γ)) / τ →
      -epsilon / 2 < height inverseMetric scale hscale j ∧ height inverseMetric scale hscale j ≤ 0 := by
  let floor := -epsilon / 2
  let l := profileLapse scale floor
  let a := fun R : ℝ => C * R ^ (-(1 + γ)) / τ
  have hdec : Tendsto a atTop (𝓝 0) := by
    simpa only [a, Pi.div_def, mul_zero, zero_div] using
      (((tendsto_rpow_neg_atTop (show 0 < 1 + γ by linarith only [hγ])).const_mul C).div
        (tendsto_const_nhds (x := τ)) hτ.ne')
  have hlim : Tendsto (fun R : ℝ => 1 + l ^ 2 * a R ^ 2) atTop (𝓝 1) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using
      (((hdec.pow 2).const_mul (l ^ 2)).const_add 1)
  have hthreshold : 1 < Real.exp (8 * (0 - floor)) := Real.one_lt_exp_iff.mpr
    (by dsimp only [floor]; linarith only [hepsilon])
  filter_upwards [hlim.eventually_lt_const hthreshold] with R hR
  intro g j hz hs
  have hq : 0 ≤ slopeNormSq g j := le_max_left _ _
  have hsq : slopeNormSq g j ≤ a R ^ 2 := by
    rw [← Real.sq_sqrt hq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  constructor
  · apply (lt_height_iff_at_floor g scale hscale j floor).2
    rw [hz]
    change 1 + l ^ 2 * slopeNormSq g j < _
    linarith only [hR, mul_le_mul_of_nonneg_left hsq (sq_nonneg l)]
  · have heq := height_eq_residual g scale hscale j
    rw [hz] at heq
    unfold heightResidual at heq
    have hlog := Real.log_nonneg (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg (profileLapse scale (height g scale hscale j))) hq))
    linarith only [heq, hlog]

end JSPPenrose.FixedProfileJet
