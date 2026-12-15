module

public import JSPPenrose.MorreyRieszL2
public import JSPPenrose.CauchySquareIntegral

/-! Pointwise control of the far part of the order-one Riesz kernel. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal

theorem far_riesz_two_lintegral_sq_le
    (center point : EuclideanSpace ℝ (Fin 3)) (radius cutoffRadius epsilon : ℝ)
    (hradius : 0 < radius) (hcutoff : 0 < cutoffRadius) (hepsilon : 0 < epsilon)
    (hepsilonSmall : epsilon < 1) (hpoint : point ∈ ball center radius)
    (value : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hvalue : Measurable value) :
    (∫⁻ other in ball center radius,
      if cutoffRadius ≤ dist point other then value other *
        ENNReal.ofReal ((dist point other) ^ (-2 : ℝ)) else 0) ^ (2 : ℕ) ≤
      ENNReal.ofReal (cutoffRadius ^ (-(1 + epsilon))) *
      ENNReal.ofReal (((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
        (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)) *
      ∫⁻ other in ball center radius, value other ^ (2 : ℕ) := by
  classical
  let first := fun other => if cutoffRadius ≤ dist point other then
    value other ^ (2 : ℕ) * ENNReal.ofReal ((dist point other) ^ (-(1 + epsilon))) else 0
  let second := fun other => ENNReal.ofReal ((dist point other) ^ (-(3 - epsilon)))
  have hfirst : Measurable first := by
    apply Measurable.ite (measurableSet_le measurable_const (continuous_const.dist continuous_id).measurable)
    · exact (hvalue.pow_const 2).mul
        (((continuous_const.dist continuous_id).measurable.pow measurable_const).ennreal_ofReal)
    · exact measurable_const
  have hsecond : Measurable second :=
    ((continuous_const.dist continuous_id).measurable.pow measurable_const).ennreal_ofReal
  have hfactor (other : EuclideanSpace ℝ (Fin 3)) :
      first other ^ (1 / 2 : ℝ) * second other ^ (1 / 2 : ℝ) =
        if cutoffRadius ≤ dist point other then value other *
          ENNReal.ofReal ((dist point other) ^ (-2 : ℝ)) else 0 := by
    by_cases hfar : cutoffRadius ≤ dist point other
    · have hdistance : 0 < dist point other := lt_of_lt_of_le hcutoff hfar
      dsimp only [first, second]
      rw [if_pos hfar, if_pos hfar, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      have hroot : (value other ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = value other := by
        rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
        norm_num
      rw [hroot, mul_assoc]
      apply congrArg (fun kernel : ℝ≥0∞ => value other * kernel)
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hdistance.le _) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hdistance.le _) (by norm_num),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hdistance.le _) _),
        ← Real.rpow_mul hdistance.le, ← Real.rpow_mul hdistance.le, ← Real.rpow_add hdistance]
      apply congrArg ENNReal.ofReal
      apply congrArg (fun exponent : ℝ => (dist point other) ^ exponent)
      ring
    · simp only [first, second, hfar, ↓reduceIte,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2), zero_mul]
  have hcauchy := lintegral_sqrt_product_sq_le (volume.restrict (ball center radius))
    first second hfirst hsecond
  have hfirstBound : (∫⁻ other in ball center radius, first other) ≤
      ENNReal.ofReal (cutoffRadius ^ (-(1 + epsilon))) *
        ∫⁻ other in ball center radius, value other ^ (2 : ℕ) := by
    calc
      _ ≤ ∫⁻ other in ball center radius,
          ENNReal.ofReal (cutoffRadius ^ (-(1 + epsilon))) * value other ^ (2 : ℕ) := by
        apply lintegral_mono
        intro other
        by_cases hfar : cutoffRadius ≤ dist point other
        · dsimp only [first]
          rw [if_pos hfar, mul_comm (ENNReal.ofReal (cutoffRadius ^ (-(1 + epsilon))))]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_nonpos hcutoff hfar (by linarith))) _
        · simp only [first, hfar, ↓reduceIte]
          exact zero_le
      _ = _ := lintegral_const_mul _ (hvalue.pow_const 2)
  have hsubset : ball center radius ⊆ ball point (2 * radius) := by
    intro other hother
    apply mem_ball.mpr
    have hpointDistance : dist center point < radius := by simpa only [mem_ball, dist_comm] using hpoint
    exact (dist_triangle other center point).trans_lt (by linarith [mem_ball.mp hother])
  have hvolume (base : EuclideanSpace ℝ (Fin 3)) (size : ℝ) (hsize : 0 < size) :
      volume (closedBall base size) ≤ ENNReal.ofReal ((Real.pi * 4 / 3) * size ^ (3 : ℝ)) := by
    rw [EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow hsize.le,
      ← ENNReal.ofReal_mul (pow_nonneg hsize.le _)]
    apply le_of_eq
    congr 1
    change size^3 * (Real.pi*4/3) = (Real.pi*4/3) * size^((3:ℕ):ℝ)
    rw [Real.rpow_natCast, mul_comm]
  have hsecondBound : (∫⁻ other in ball center radius, second other) ≤
      ENNReal.ofReal (((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
        (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)) := by
    have hfull := riesz_potential_le_of_morrey_closedBall volume point (2 * radius)
      (Real.pi * 4 / 3) 3 (3 - epsilon) (by positivity) (by positivity)
      (by linarith) (by linarith) (fun size hsize _ => hvolume point size hsize)
    apply (lintegral_mono_set (μ := volume) hsubset).trans
    simpa only [second, show (3 : ℝ) - (3 - epsilon) = epsilon by ring] using hfull
  simp only [hfactor] at hcauchy
  exact hcauchy.trans (by
    calc
      _ ≤ _ := mul_le_mul' hfirstBound hsecondBound
      _ = _ := by ac_rfl)

end

end JSPPenrose
