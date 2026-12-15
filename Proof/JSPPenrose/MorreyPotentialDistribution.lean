module

public import JSPPenrose.MorreyNearKernelL2
public import JSPPenrose.MorreyFarKernel
public import JSPPenrose.NearFarDistribution

/-! A distribution estimate for the actual Riesz potential, with the cutoff radius explicit. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem riesz_potential_distribution_at_scale
    (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure]
    (center : EuclideanSpace ℝ (Fin 3)) (radius cutoffRadius commonRadius bound beta epsilon threshold : ℝ)
    (hradius : 0 < radius) (hcutoff : 0 < cutoffRadius) (hsmall : cutoffRadius ≤ commonRadius)
    (hbound : 0 ≤ bound) (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon < 1)
    (hgap : epsilon < beta) (hthreshold : 0 < threshold)
    (hmorrey : ∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
      measure (closedBall point size) ≤ ENNReal.ofReal (bound * size ^ (1 + beta)))
    (value : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hvalue : Measurable value)
    (hfarSmall : ENNReal.ofReal (cutoffRadius ^ (-(1 + epsilon))) *
      ENNReal.ofReal (((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
        (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)) *
      (∫⁻ point in ball center radius, value point ^ (2 : ℕ)) ≤
        ENNReal.ofReal ((threshold / 2) ^ (2 : ℕ))) :
    (measure.restrict (ball center radius)) {point |
      ENNReal.ofReal threshold ≤ ∫⁻ other in ball center radius, value other *
        ENNReal.ofReal ((dist point other) ^ (-2 : ℝ))} ≤
      (ENNReal.ofReal (((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
          cutoffRadius ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)) *
        ENNReal.ofReal (((2 : ℝ) ^ (1 + epsilon) * bound * cutoffRadius ^ (beta - epsilon)) /
          (1 - (1 / 2 : ℝ) ^ (beta - epsilon))) *
        ∫⁻ point in ball center radius, value point ^ (2 : ℕ)) /
          ENNReal.ofReal ((threshold / 2) ^ (2 : ℕ)) := by
  classical
  let kernel := fun point other : EuclideanSpace ℝ (Fin 3) =>
    value other * ENNReal.ofReal ((dist point other) ^ (-2 : ℝ))
  let nearKernel := fun point other => if dist point other < cutoffRadius then kernel point other else 0
  let farKernel := fun point other => if cutoffRadius ≤ dist point other then kernel point other else 0
  let potential := fun point => ∫⁻ other in ball center radius, kernel point other
  let nearPart := fun point => ∫⁻ other in ball center radius, nearKernel point other
  let farPart := fun point => ∫⁻ other in ball center radius, farKernel point other
  have hkernel : Measurable (Function.uncurry kernel) :=
    (hvalue.comp measurable_snd).mul
      (((continuous_fst.dist continuous_snd).measurable.pow measurable_const).ennreal_ofReal)
  have hnearKernel : Measurable (Function.uncurry nearKernel) :=
    Measurable.ite (measurableSet_lt (continuous_fst.dist continuous_snd).measurable measurable_const)
      hkernel measurable_const
  have hnear : Measurable nearPart := hnearKernel.lintegral_prod_right
  have hdecomposition (point : EuclideanSpace ℝ (Fin 3)) : potential point = nearPart point + farPart point := by
    have hsum : kernel point = nearKernel point + farKernel point := by
      funext other
      by_cases hclose : dist point other < cutoffRadius
      · simp only [nearKernel, farKernel, hclose, not_le.mpr hclose, ↓reduceIte,
          Pi.add_apply, add_zero]
      · simp only [nearKernel, farKernel, hclose, le_of_not_gt hclose, ↓reduceIte,
          Pi.add_apply, zero_add]
    dsimp only [potential, nearPart, farPart]
    rw [hsum]
    exact lintegral_add_left hnearKernel.of_uncurry_left (farKernel point)
  have hfar : ∀ᵐ point ∂measure.restrict (ball center radius),
      farPart point ≤ ENNReal.ofReal (threshold / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with point hpoint
    have h := (far_riesz_two_lintegral_sq_le center point radius cutoffRadius epsilon hradius hcutoff
      hepsilon hepsilonSmall hpoint value hvalue).trans hfarSmall
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
    change (farPart point)^((2:ℕ):ℝ) ≤ (ENNReal.ofReal (threshold/2))^((2:ℕ):ℝ)
    rw [ENNReal.rpow_natCast,ENNReal.rpow_natCast]
    simpa only [farPart, farKernel, kernel, ENNReal.ofReal_pow (by linarith : 0 ≤ threshold / 2)] using h
  have hdistribution := measure_high_potential_le_near_energy (measure.restrict (ball center radius))
    potential nearPart farPart threshold hthreshold hnear (Eventually.of_forall hdecomposition) hfar
  have hnearBound := near_riesz_two_lintegral_sq_le_of_morrey measure center radius cutoffRadius commonRadius
    bound beta epsilon hcutoff hsmall hbound hepsilon hepsilonSmall hgap hmorrey value hvalue
  exact hdistribution.trans (ENNReal.div_le_div_right hnearBound _)

end

end JSPPenrose
