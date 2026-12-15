module

public import JSPPenrose.MorreyRieszPotential
public import JSPPenrose.WeightedKernelL2

/-! The order-one Riesz potential maps volume L2 into L2 of a Morrey measure in dimension three. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

private theorem riesz_kernel_square_root_product
    (distance epsilon : ℝ) (hdistance : 0 ≤ distance) (hepsilon : 0 < epsilon)
    (hepsilonSmall : epsilon < 1) :
    ENNReal.ofReal (distance ^ (-(1 + epsilon))) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (distance ^ (-(3 - epsilon))) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (distance ^ (-2 : ℝ)) := by
  by_cases hzero : distance = 0
  · simp only [hzero, Real.zero_rpow (by linarith : -(1 + epsilon) ≠ 0),
      Real.zero_rpow (by linarith : -(3 - epsilon) ≠ 0),
      Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0), ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), zero_mul]
  have hpositive : 0 < distance := lt_of_le_of_ne hdistance (Ne.symm hzero)
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hdistance _) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hdistance _) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hdistance _) _),
    ← Real.rpow_mul hdistance, ← Real.rpow_mul hdistance, ← Real.rpow_add hpositive]
  apply congrArg ENNReal.ofReal
  apply congrArg (fun exponent : ℝ => distance ^ exponent)
  ring

theorem riesz_two_lintegral_sq_le_of_morrey
    (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure]
    (center : EuclideanSpace ℝ (Fin 3)) (radius commonRadius bound beta epsilon : ℝ)
    (hradius : 0 < radius) (hsmall : 2 * radius ≤ commonRadius) (hbound : 0 ≤ bound)
    (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon < 1) (hgap : epsilon < beta)
    (hmorrey : ∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
      measure (closedBall point size) ≤ ENNReal.ofReal (bound * size ^ (1 + beta)))
    (value : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hvalue : Measurable value) :
    (∫⁻ point in ball center radius,
      (∫⁻ other in ball center radius, value other *
        ENNReal.ofReal ((dist point other) ^ (-2 : ℝ))) ^ (2 : ℕ) ∂measure) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
        (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)) *
      ENNReal.ofReal (((2 : ℝ) ^ (1 + epsilon) * bound *
        (2 * radius) ^ (beta - epsilon)) / (1 - (1 / 2 : ℝ) ^ (beta - epsilon))) *
      ∫⁻ point in ball center radius, value point ^ (2 : ℕ) := by
  let leftKernel := fun point other : EuclideanSpace ℝ (Fin 3) =>
    ENNReal.ofReal ((dist point other) ^ (-(1 + epsilon)))
  let rightKernel := fun point other : EuclideanSpace ℝ (Fin 3) =>
    ENNReal.ofReal ((dist point other) ^ (-(3 - epsilon)))
  let rowBound := ENNReal.ofReal (((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
    (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon))
  let columnBound := ENNReal.ofReal (((2 : ℝ) ^ (1 + epsilon) * bound *
    (2 * radius) ^ (beta - epsilon)) / (1 - (1 / 2 : ℝ) ^ (beta - epsilon)))
  have hleft : Measurable (Function.uncurry leftKernel) :=
    ((continuous_fst.dist continuous_snd).measurable.pow measurable_const).ennreal_ofReal
  have hright : Measurable (Function.uncurry rightKernel) :=
    ((continuous_fst.dist continuous_snd).measurable.pow measurable_const).ennreal_ofReal
  have hsubset (point : EuclideanSpace ℝ (Fin 3)) (hpoint : point ∈ ball center radius) :
      ball center radius ⊆ ball point (2 * radius) := by
    intro other hother
    apply mem_ball.mpr
    have hpointDistance : dist center point < radius := by
      simpa only [mem_ball, dist_comm] using hpoint
    exact (dist_triangle other center point).trans_lt (by linarith [mem_ball.mp hother])
  have hvolume (point : EuclideanSpace ℝ (Fin 3)) (size : ℝ) (hsize : 0 < size) :
      volume (closedBall point size) ≤ ENNReal.ofReal ((Real.pi * 4 / 3) * size ^ (3 : ℝ)) := by
    rw [EuclideanSpace.volume_closedBall_fin_three,
      ← ENNReal.ofReal_pow hsize.le, ← ENNReal.ofReal_mul (pow_nonneg hsize.le _)]
    apply le_of_eq
    congr 1
    change size^3 * (Real.pi*4/3) = (Real.pi*4/3) * size^((3:ℕ):ℝ)
    rw [Real.rpow_natCast, mul_comm]
  have hrow : ∀ᵐ point ∂measure.restrict (ball center radius),
      ∫⁻ other in ball center radius, rightKernel point other ≤ rowBound := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with point hpoint
    have hfull := riesz_potential_le_of_morrey_closedBall volume point (2 * radius)
      (Real.pi * 4 / 3) 3 (3 - epsilon) (by positivity) (by positivity)
      (by linarith) (by linarith)
      (fun size hsize _ => hvolume point size hsize)
    have hrestrict := lintegral_mono_set (μ := volume)
      (f := rightKernel point) (hsubset point hpoint)
    exact hrestrict.trans (by
      simpa only [rowBound, rightKernel, show (3 : ℝ) - (3 - epsilon) = epsilon by ring]
        using hfull)
  have hcolumn : ∀ᵐ other ∂volume.restrict (ball center radius),
      ∫⁻ point in ball center radius, leftKernel point other ∂measure ≤ columnBound := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with other hother
    have hfull := riesz_potential_le_of_morrey_closedBall measure other (2 * radius)
      bound (1 + beta) (1 + epsilon) (by positivity) hbound (by linarith)
      (by linarith) (fun size hsize hle => hmorrey other hother size hsize (hle.trans hsmall))
    have hrestrict := lintegral_mono_set (μ := measure)
      (f := fun point => ENNReal.ofReal ((dist other point) ^ (-(1 + epsilon)))) (hsubset other hother)
    calc _ = ∫⁻ point in ball center radius, ENNReal.ofReal ((dist other point) ^ (-(1 + epsilon))) ∂measure := by simp only [leftKernel,dist_comm other]
         _ ≤ _ := hrestrict.trans (by
      simpa only [columnBound, show (1 + beta) - (1 + epsilon) = beta - epsilon by ring] using hfull)
  have hresult := weighted_kernel_lintegral_sq_le (measure.restrict (ball center radius))
    (volume.restrict (ball center radius)) leftKernel rightKernel value hleft hright hvalue
    rowBound columnBound hrow hcolumn
  have hkernel (point other : EuclideanSpace ℝ (Fin 3)) :
      leftKernel point other ^ (1 / 2 : ℝ) * rightKernel point other ^ (1 / 2 : ℝ) =
        ENNReal.ofReal ((dist point other) ^ (-2 : ℝ)) :=
    riesz_kernel_square_root_product _ _ dist_nonneg hepsilon hepsilonSmall
  simpa only [mul_assoc, hkernel, rowBound, columnBound] using hresult

end

end JSPPenrose
