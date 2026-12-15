module

public import JSPPenrose.MorreyRieszL2

/-! The near part of the order-one kernel has a small L2 norm at the cutoff radius. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal

theorem near_riesz_two_lintegral_sq_le_of_morrey
    (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure]
    (center : EuclideanSpace ℝ (Fin 3)) (radius cutoffRadius commonRadius bound beta epsilon : ℝ)
    (hcutoff : 0 < cutoffRadius) (hsmall : cutoffRadius ≤ commonRadius) (hbound : 0 ≤ bound)
    (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon < 1) (hgap : epsilon < beta)
    (hmorrey : ∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
      measure (closedBall point size) ≤ ENNReal.ofReal (bound * size ^ (1 + beta)))
    (value : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hvalue : Measurable value) :
    (∫⁻ point in ball center radius,
      (∫⁻ other in ball center radius,
        if dist point other < cutoffRadius then value other *
          ENNReal.ofReal ((dist point other) ^ (-2 : ℝ)) else 0) ^ (2 : ℕ) ∂measure) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
        cutoffRadius ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)) *
      ENNReal.ofReal (((2 : ℝ) ^ (1 + epsilon) * bound *
        cutoffRadius ^ (beta - epsilon)) / (1 - (1 / 2 : ℝ) ^ (beta - epsilon))) *
      ∫⁻ point in ball center radius, value point ^ (2 : ℕ) := by
  classical
  let leftKernel := fun point other : EuclideanSpace ℝ (Fin 3) =>
    if dist point other < cutoffRadius then ENNReal.ofReal ((dist point other) ^ (-(1 + epsilon))) else 0
  let rightKernel := fun point other : EuclideanSpace ℝ (Fin 3) =>
    if dist point other < cutoffRadius then ENNReal.ofReal ((dist point other) ^ (-(3 - epsilon))) else 0
  let rowBound := ENNReal.ofReal (((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
    cutoffRadius ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon))
  let columnBound := ENNReal.ofReal (((2 : ℝ) ^ (1 + epsilon) * bound *
    cutoffRadius ^ (beta - epsilon)) / (1 - (1 / 2 : ℝ) ^ (beta - epsilon)))
  have hleft : Measurable (Function.uncurry leftKernel) := by
    apply Measurable.ite (measurableSet_lt (continuous_fst.dist continuous_snd).measurable measurable_const)
    · exact ((continuous_fst.dist continuous_snd).measurable.pow measurable_const).ennreal_ofReal
    · exact measurable_const
  have hright : Measurable (Function.uncurry rightKernel) := by
    apply Measurable.ite (measurableSet_lt (continuous_fst.dist continuous_snd).measurable measurable_const)
    · exact ((continuous_fst.dist continuous_snd).measurable.pow measurable_const).ennreal_ofReal
    · exact measurable_const
  have hvolume (point : EuclideanSpace ℝ (Fin 3)) (size : ℝ) (hsize : 0 < size) :
      volume (closedBall point size) ≤ ENNReal.ofReal ((Real.pi * 4 / 3) * size ^ (3 : ℝ)) := by
    rw [EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow hsize.le,
      ← ENNReal.ofReal_mul (pow_nonneg hsize.le _)]
    apply le_of_eq
    congr 1
    change size^3 * (Real.pi*4/3) = (Real.pi*4/3) * size^((3:ℕ):ℝ)
    rw [Real.rpow_natCast, mul_comm]
  have hrow (point : EuclideanSpace ℝ (Fin 3)) :
      ∫⁻ other in ball center radius, rightKernel point other ≤ rowBound := by
    have hidentity : rightKernel point = (ball point cutoffRadius).indicator
        (fun other => ENNReal.ofReal ((dist point other) ^ (-(3 - epsilon)))) := by
      funext other
      simp only [rightKernel, indicator, mem_ball, dist_comm]
    rw [hidentity, setLIntegral_indicator measurableSet_ball]
    apply (lintegral_mono_set inter_subset_left).trans
    have hfull := riesz_potential_le_of_morrey_closedBall volume point cutoffRadius
      (Real.pi * 4 / 3) 3 (3 - epsilon) hcutoff (by positivity) (by linarith) (by linarith)
      (fun size hsize _ => hvolume point size hsize)
    simpa only [rowBound, show (3 : ℝ) - (3 - epsilon) = epsilon by ring] using hfull
  have hcolumn : ∀ᵐ other ∂volume.restrict (ball center radius),
      ∫⁻ point in ball center radius, leftKernel point other ∂measure ≤ columnBound := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with other hother
    have hidentity : (fun point => leftKernel point other) = (ball other cutoffRadius).indicator
        (fun point => ENNReal.ofReal ((dist other point) ^ (-(1 + epsilon)))) := by
      funext point
      simp only [leftKernel, indicator, mem_ball, dist_comm]
    rw [hidentity, setLIntegral_indicator measurableSet_ball]
    apply (lintegral_mono_set inter_subset_left).trans
    have hfull := riesz_potential_le_of_morrey_closedBall measure other cutoffRadius bound
      (1 + beta) (1 + epsilon) hcutoff hbound (by linarith) (by linarith)
      (fun size hsize hle => hmorrey other hother size hsize (hle.trans hsmall))
    simpa only [columnBound, show (1 + beta) - (1 + epsilon) = beta - epsilon by ring] using hfull
  have hresult := weighted_kernel_lintegral_sq_le (measure.restrict (ball center radius))
    (volume.restrict (ball center radius)) leftKernel rightKernel value hleft hright hvalue
    rowBound columnBound (Eventually.of_forall hrow) hcolumn
  have hkernel (point other : EuclideanSpace ℝ (Fin 3)) :
      value other * leftKernel point other ^ (1 / 2 : ℝ) * rightKernel point other ^ (1 / 2 : ℝ) =
        if dist point other < cutoffRadius then value other *
          ENNReal.ofReal ((dist point other) ^ (-2 : ℝ)) else 0 := by
    by_cases hclose : dist point other < cutoffRadius
    · simp only [leftKernel, rightKernel, hclose, ↓reduceIte, mul_assoc]
      apply congrArg (fun kernel : ℝ≥0∞ => value other * kernel)
      by_cases hzero : dist point other = 0
      · simp only [hzero, Real.zero_rpow (by linarith : -(1 + epsilon) ≠ 0),
          Real.zero_rpow (by linarith : -(3 - epsilon) ≠ 0),
          Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0), ENNReal.ofReal_zero,
          ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), zero_mul]
      have hpositive : 0 < dist point other := lt_of_le_of_ne dist_nonneg (Ne.symm hzero)
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg dist_nonneg _) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg dist_nonneg _) (by norm_num),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg dist_nonneg _) _),
        ← Real.rpow_mul dist_nonneg, ← Real.rpow_mul dist_nonneg, ← Real.rpow_add hpositive]
      apply congrArg ENNReal.ofReal
      apply congrArg (fun exponent : ℝ => (dist point other) ^ exponent)
      ring
    · simp only [leftKernel, rightKernel, hclose, ↓reduceIte,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_zero]
  simpa only [hkernel, rowBound, columnBound] using hresult

end

end JSPPenrose
