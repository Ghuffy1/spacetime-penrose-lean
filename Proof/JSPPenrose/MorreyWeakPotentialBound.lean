module

public import JSPPenrose.MorreyPotentialDistribution
public import JSPPenrose.MorreyDistributionAlgebra

/-! A weak-Lp bound above exponent two for the actual order-one Riesz potential. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal

theorem riesz_potential_high_level_bound
    (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure]
    (center : EuclideanSpace ℝ (Fin 3)) (radius commonRadius bound beta epsilon threshold : ℝ)
    (hradius : 0 < radius) (hsmall : radius ≤ commonRadius) (hbound : 0 ≤ bound)
    (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon < 1) (hgap : epsilon < beta)
    (value : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hvalue : Measurable value)
    (hmorrey : ∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
      measure (closedBall point size) ≤ ENNReal.ofReal (bound * size ^ (1 + beta)))
    (energy : ℝ) (henergy : 0 < energy)
    (henergyBound : (∫⁻ point in ball center radius, value point ^ (2 : ℕ)) ≤ ENNReal.ofReal energy)
    (hthreshold : 0 < threshold)
    (hlarge :
      (4 * (((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) * (2 * radius) ^ epsilon) /
        (1 - (1 / 2 : ℝ) ^ epsilon)) * energy) * radius ^ (-(1 + epsilon)) ≤ threshold ^ (2 : ℕ)) :
    let farCoefficient := 4 * (((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
      (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)) * energy
    let nearCoefficient := 16 * (Real.pi * 4 / 3) * bound /
      ((1 - (1 / 2 : ℝ) ^ epsilon) * (1 - (1 / 2 : ℝ) ^ (beta - epsilon)))
    (measure.restrict (ball center radius)) {point |
      ENNReal.ofReal threshold ≤ ∫⁻ other in ball center radius, value other *
        ENNReal.ofReal ((dist point other) ^ (-2 : ℝ))} ≤
      ENNReal.ofReal ((4 * (nearCoefficient * energy) *
        farCoefficient ^ (beta / (1 + epsilon))) *
          threshold ^ (-(2 + 2 * beta / (1 + epsilon)))) := by
  let rowBound := ((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
    (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)
  let farCoefficient := 4 * rowBound * energy
  let nearCoefficient := 16 * (Real.pi * 4 / 3) * bound /
    ((1 - (1 / 2 : ℝ) ^ epsilon) * (1 - (1 / 2 : ℝ) ^ (beta - epsilon)))
  have hdenominator : 0 < 1 - (1 / 2 : ℝ) ^ epsilon :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hepsilon)
  have hgapDenominator : 0 < 1 - (1 / 2 : ℝ) ^ (beta - epsilon) :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hgap))
  have hrow : 0 < rowBound := by
    dsimp only [rowBound]
    positivity
  have hfarCoefficient : 0 < farCoefficient := by dsimp only [farCoefficient]; positivity
  let cutoff := (farCoefficient / threshold ^ (2 : ℕ)) ^ ((1 + epsilon)⁻¹)
  obtain ⟨hcutoff, hcutoffRadius, hbalance⟩ := balanced_potential_cutoff radius farCoefficient
    (1 + epsilon) threshold hradius hfarCoefficient (by linarith) hthreshold hlarge
  have hfarSmall : ENNReal.ofReal (cutoff ^ (-(1 + epsilon))) * ENNReal.ofReal rowBound *
      (∫⁻ point in ball center radius, value point ^ (2 : ℕ)) ≤
        ENNReal.ofReal ((threshold / 2) ^ (2 : ℕ)) := by
    calc
      _ ≤ ENNReal.ofReal (cutoff ^ (-(1 + epsilon))) * ENNReal.ofReal rowBound *
          ENNReal.ofReal energy := mul_le_mul_right henergyBound _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hcutoff.le _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hcutoff.le _) hrow.le)]
        apply congrArg ENNReal.ofReal
        have h := hbalance
        change (4 * rowBound * energy) * cutoff ^ (-(1 + epsilon)) = threshold ^ (2 : ℕ) at h
        nlinarith only [h]
  have hdistribution := riesz_potential_distribution_at_scale measure center radius cutoff commonRadius
    bound beta epsilon threshold hradius hcutoff (hcutoffRadius.trans hsmall) hbound hepsilon
    hepsilonSmall hgap hthreshold hmorrey value hvalue hfarSmall
  have hbounded := hdistribution.trans (ENNReal.div_le_div_right
    (mul_le_mul_right henergyBound _) _)
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)] at hbounded
  have hnear := near_kernel_coefficient_product cutoff bound beta epsilon hcutoff
  have hformula :
      (((((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) * cutoff ^ epsilon) /
          (1 - (1 / 2 : ℝ) ^ epsilon)) *
        (((2 : ℝ) ^ (1 + epsilon) * bound * cutoff ^ (beta - epsilon)) /
          (1 - (1 / 2 : ℝ) ^ (beta - epsilon)))) * energy) / (threshold / 2) ^ (2 : ℕ) =
      (4 * (nearCoefficient * energy) * farCoefficient ^ (beta / (1 + epsilon))) *
        threshold ^ (-(2 + 2 * beta / (1 + epsilon))) := by
    rw [hnear]
    have hreassociate : ((nearCoefficient * cutoff ^ beta) * energy) / (threshold / 2) ^ (2 : ℕ) =
        ((nearCoefficient * energy) * cutoff ^ beta) / (threshold / 2) ^ (2 : ℕ) := by ring
    rw [hreassociate]
    exact balanced_distribution_coefficient farCoefficient (nearCoefficient * energy)
      threshold (1 + epsilon) beta hfarCoefficient hthreshold
  simpa only [hformula] using hbounded

end

end JSPPenrose
