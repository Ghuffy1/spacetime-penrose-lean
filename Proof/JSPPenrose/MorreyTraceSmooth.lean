module

public import JSPPenrose.MorreyRieszL2
public import JSPPenrose.SquaredMeanBound
public import EllipticPdes.Embedding.RayIntegral

/-! A local trace estimate for smooth functions and an actual Morrey measure. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal

theorem smooth_oscillation_l2_morrey_trace
    (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure]
    (center : EuclideanSpace ℝ (Fin 3)) (radius commonRadius bound beta epsilon : ℝ)
    (hradius : 0 < radius) (hsmall : 2 * radius ≤ commonRadius) (hbound : 0 ≤ bound)
    (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon < 1) (hgap : epsilon < beta)
    (hmorrey : ∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
      measure (closedBall point size) ≤ ENNReal.ofReal (bound * size ^ (1 + beta)))
    (function : EuclideanSpace ℝ (Fin 3) → ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) function) :
    (∫⁻ point in ball center radius,
      ENNReal.ofReal (‖function point - ⨍ other in ball center radius, function other‖ ^ (2 : ℕ)) ∂measure) ≤
      ENNReal.ofReal (((2 * radius) ^ (3 : ℕ) /
        (3 * volume.real (ball center radius))) ^ (2 : ℕ)) *
      (ENNReal.ofReal (((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
        (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)) *
      ENNReal.ofReal (((2 : ℝ) ^ (1 + epsilon) * bound *
        (2 * radius) ^ (beta - epsilon)) / (1 - (1 / 2 : ℝ) ^ (beta - epsilon))) *
      ∫⁻ point in ball center radius, ENNReal.ofReal (‖fderiv ℝ function point‖ ^ (2 : ℕ))) := by
  let factor := (2 * radius) ^ (3 : ℕ) / (3 * volume.real (ball center radius))
  let potential := fun point : EuclideanSpace ℝ (Fin 3) =>
    ∫⁻ other in ball center radius, ENNReal.ofReal ‖fderiv ℝ function other‖ *
      ENNReal.ofReal ((dist point other) ^ (-2 : ℝ))
  have hfactor : 0 ≤ factor := by
    dsimp only [factor]
    exact div_nonneg (pow_nonneg (by positivity) _) (mul_nonneg (by norm_num) measureReal_nonneg)
  have hgradient : Continuous (fun point => fderiv ℝ function point) :=
    hsmooth.continuous_fderiv (by simp)
  have hpoint (point : EuclideanSpace ℝ (Fin 3)) (hpoint : point ∈ ball center radius) :
      ENNReal.ofReal (‖function point - ⨍ other in ball center radius, function other‖ ^ (2 : ℕ)) ≤
        ENNReal.ofReal (factor ^ (2 : ℕ)) * potential point ^ (2 : ℕ) := by
    have hsubset : ball center radius ⊆ ball point (2 * radius) := by
      intro other hother
      apply mem_ball.mpr
      have hpointDistance : dist center point < radius := by
        simpa only [mem_ball, dist_comm] using hpoint
      exact (dist_triangle other center point).trans_lt (by linarith [mem_ball.mp hother])
    have hint := EllipticPdes.Embedding.riesz_potential_integrableOn
      (μ := volume) (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
      hsmooth (by norm_num : 0 < 3) center point hradius hpoint
    have hosc := EllipticPdes.Embedding.oscillation_le_potential_convex
      (μ := volume) (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
      hsmooth (by norm_num : 0 < 3) point measurableSet_ball (convex_ball center radius)
      hpoint (measure_ball_pos volume center hradius).ne' measure_ball_lt_top.ne
      (by positivity : 0 < 2 * radius) hsubset hint
    have hkernel (other : EuclideanSpace ℝ (Fin 3)) :
        ‖fderiv ℝ function other‖ / dist point other ^ (3 - 1 : ℕ) =
          ‖fderiv ℝ function other‖ * (dist point other) ^ (-2 : ℝ) := by
      simp only [show (3 - 1 : ℕ) = 2 by norm_num,
        Real.rpow_neg dist_nonneg, Real.rpow_two, div_eq_mul_inv]
    have hintProduct : IntegrableOn (fun other => ‖fderiv ℝ function other‖ *
        (dist point other) ^ (-2 : ℝ)) (ball center radius) volume := by
      exact hint.congr (Eventually.of_forall hkernel)
    have hpotential : ENNReal.ofReal
        (∫ other in ball center radius, ‖fderiv ℝ function other‖ /
          dist point other ^ (3 - 1 : ℕ)) = potential point := by
      simp_rw [hkernel]
      rw [ofReal_integral_eq_lintegral_ofReal hintProduct
        (Eventually.of_forall fun other => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _))]
      exact lintegral_congr fun other => ENNReal.ofReal_mul (norm_nonneg _)
    have hextended := ENNReal.ofReal_le_ofReal hosc
    change ENNReal.ofReal ‖function point - ⨍ other in ball center radius, function other‖ ≤
      ENNReal.ofReal (factor * ∫ other in ball center radius,
        ‖fderiv ℝ function other‖ / dist point other ^ (3 - 1 : ℕ)) at hextended
    rw [ENNReal.ofReal_mul hfactor, hpotential] at hextended
    have hsquared := pow_le_pow_left₀ zero_le hextended 2
    simpa only [ENNReal.ofReal_pow (norm_nonneg _), mul_pow,
      ← ENNReal.ofReal_pow hfactor] using hsquared
  have hkernelBound := riesz_two_lintegral_sq_le_of_morrey measure center radius commonRadius
    bound beta epsilon hradius hsmall hbound hepsilon hepsilonSmall hgap hmorrey
    (fun point => ENNReal.ofReal ‖fderiv ℝ function point‖) hgradient.norm.measurable.ennreal_ofReal
  calc
    _ ≤ ∫⁻ point in ball center radius, ENNReal.ofReal (factor ^ (2 : ℕ)) *
        potential point ^ (2 : ℕ) ∂measure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with point hp
      exact hpoint point hp
    _ = ENNReal.ofReal (factor ^ (2 : ℕ)) *
        ∫⁻ point in ball center radius, potential point ^ (2 : ℕ) ∂measure :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (factor ^ (2 : ℕ)) * _ := mul_le_mul_right hkernelBound _
    _ = _ := by
      simp only [ENNReal.ofReal_pow (norm_nonneg _), mul_assoc, factor]

theorem smooth_l2_morrey_trace
    (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure]
    (center : EuclideanSpace ℝ (Fin 3)) (radius commonRadius bound beta epsilon : ℝ)
    (hradius : 0 < radius) (hsmall : 2 * radius ≤ commonRadius) (hbound : 0 ≤ bound)
    (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon < 1) (hgap : epsilon < beta)
    (hmorrey : ∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
      measure (closedBall point size) ≤ ENNReal.ofReal (bound * size ^ (1 + beta)))
    (function : EuclideanSpace ℝ (Fin 3) → ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) function) :
    (∫⁻ point in ball center radius, ENNReal.ofReal (function point ^ (2 : ℕ)) ∂measure) ≤
      2 * ENNReal.ofReal (((2 * radius) ^ (3 : ℕ) /
        (3 * volume.real (ball center radius))) ^ (2 : ℕ)) *
      (ENNReal.ofReal (((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
        (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)) *
      ENNReal.ofReal (((2 : ℝ) ^ (1 + epsilon) * bound *
        (2 * radius) ^ (beta - epsilon)) / (1 - (1 / 2 : ℝ) ^ (beta - epsilon))) *
        ∫⁻ point in ball center radius, ENNReal.ofReal (‖fderiv ℝ function point‖ ^ (2 : ℕ))) +
      2 * ENNReal.ofReal (bound * radius ^ (1 + beta) /
        volume.real (ball center radius)) *
        ∫⁻ point in ball center radius, ENNReal.ofReal (function point ^ (2 : ℕ)) := by
  let mean := ⨍ point in ball center radius, function point
  let factor := (2 * radius) ^ (3 : ℕ) / (3 * volume.real (ball center radius))
  let kernelBound :=
    ENNReal.ofReal (((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
      (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)) *
    ENNReal.ofReal (((2 : ℝ) ^ (1 + epsilon) * bound *
      (2 * radius) ^ (beta - epsilon)) / (1 - (1 / 2 : ℝ) ^ (beta - epsilon)))
  letI : IsFiniteMeasure (volume.restrict (ball center radius)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨functionBound, hfunctionBound⟩ :=
    ((isCompact_closedBall center radius).image hsmooth.continuous.norm).bddAbove
  have hfunction : MemLp function 2 (volume.restrict (ball center radius)) := by
    apply MemLp.of_bound hsmooth.continuous.aestronglyMeasurable functionBound
    filter_upwards [ae_restrict_mem measurableSet_ball] with point hpoint
    exact hfunctionBound ⟨point, ball_subset_closedBall hpoint, rfl⟩
  have hvolume : 0 < volume.real (ball center radius) :=
    ENNReal.toReal_pos (measure_ball_pos volume center hradius).ne' measure_ball_lt_top.ne
  have hvolumeRestrict : (volume.restrict (ball center radius)).real univ =
      volume.real (ball center radius) := by
    simp only [measureReal_def, Measure.restrict_apply_univ]
  have hmean := sq_average_le_integral_sq (volume.restrict (ball center radius)) function hfunction
    (by rw [hvolumeRestrict]; exact hvolume)
  have hmeanExtended : ENNReal.ofReal (mean ^ (2 : ℕ)) ≤
      ENNReal.ofReal ((volume.real (ball center radius))⁻¹) *
        ∫⁻ point in ball center radius, ENNReal.ofReal (function point ^ (2 : ℕ)) := by
    have hsquare : IntegrableOn (fun point => function point ^ (2 : ℕ)) (ball center radius) volume :=
      (memLp_two_iff_integrable_sq hfunction.aestronglyMeasurable).mp hfunction
    have h := ENNReal.ofReal_le_ofReal hmean
    simpa only [mean, hvolumeRestrict, ENNReal.ofReal_mul (inv_nonneg.mpr hvolume.le),
      ofReal_integral_eq_lintegral_ofReal hsquare (Eventually.of_forall fun point => sq_nonneg _)] using h
  have hmass : measure (ball center radius) ≤ ENNReal.ofReal (bound * radius ^ (1 + beta)) :=
    (measure_mono ball_subset_closedBall).trans
      (hmorrey center (mem_ball_self hradius) radius hradius (by linarith))
  have hpoint (point : EuclideanSpace ℝ (Fin 3)) :
      ENNReal.ofReal (function point ^ (2 : ℕ)) ≤
        2 * ENNReal.ofReal (‖function point - mean‖ ^ (2 : ℕ)) +
          2 * ENNReal.ofReal (mean ^ (2 : ℕ)) := by
    have hreal : function point ^ (2 : ℕ) ≤
        2 * (‖function point - mean‖ ^ (2 : ℕ) + mean ^ (2 : ℕ)) := by
      simpa only [sub_add_cancel, Real.norm_eq_abs, sq_abs] using
        (add_sq_le (a := function point - mean) (b := mean))
    have h := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ENNReal.ofReal_ofNat,mul_add] at h
    exact h
  have hoscillation := smooth_oscillation_l2_morrey_trace measure center radius commonRadius
    bound beta epsilon hradius hsmall hbound hepsilon hepsilonSmall hgap hmorrey function hsmooth
  have hfm := hsmooth.continuous.measurable
  have hmeanTerm : (2 * ENNReal.ofReal (mean ^ (2 : ℕ))) * measure (ball center radius) ≤
      2 * ENNReal.ofReal (bound * radius ^ (1 + beta) / volume.real (ball center radius)) *
        ∫⁻ point in ball center radius, ENNReal.ofReal (function point ^ (2 : ℕ)) := by
    have h := mul_le_mul' (mul_le_mul_right hmeanExtended 2) hmass
    have hcoefficient : ENNReal.ofReal ((volume.real (ball center radius))⁻¹) *
        ENNReal.ofReal (bound * radius ^ (1 + beta)) =
          ENNReal.ofReal (bound * radius ^ (1 + beta) / volume.real (ball center radius)) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hvolume.le), div_eq_inv_mul]
    calc
      _ ≤ (2 * (ENNReal.ofReal ((volume.real (ball center radius))⁻¹) *
          ∫⁻ point in ball center radius, ENNReal.ofReal (function point ^ (2 : ℕ)))) *
          ENNReal.ofReal (bound * radius ^ (1 + beta)) := h
      _ = _ := by
        rw [show (2 * (ENNReal.ofReal ((volume.real (ball center radius))⁻¹) *
            ∫⁻ point in ball center radius, ENNReal.ofReal (function point ^ (2 : ℕ)))) *
              ENNReal.ofReal (bound * radius ^ (1 + beta)) =
            2 * (ENNReal.ofReal ((volume.real (ball center radius))⁻¹) *
              ENNReal.ofReal (bound * radius ^ (1 + beta))) *
              ∫⁻ point in ball center radius, ENNReal.ofReal (function point ^ (2 : ℕ)) by ac_rfl,
          hcoefficient]
  calc
    _ ≤ ∫⁻ point in ball center radius,
        (2 * ENNReal.ofReal (‖function point - mean‖ ^ (2 : ℕ)) +
          2 * ENNReal.ofReal (mean ^ (2 : ℕ))) ∂measure := lintegral_mono hpoint
    _ = 2 * (∫⁻ point in ball center radius, ENNReal.ofReal (‖function point - mean‖ ^ (2 : ℕ)) ∂measure) +
        (2 * ENNReal.ofReal (mean ^ (2 : ℕ))) * measure (ball center radius) := by
      rw [lintegral_add_left, lintegral_const_mul, lintegral_const, Measure.restrict_apply_univ]
      all_goals fun_prop
    _ ≤ 2 * (ENNReal.ofReal (factor ^ (2 : ℕ)) * kernelBound *
        ∫⁻ point in ball center radius, ENNReal.ofReal (‖fderiv ℝ function point‖ ^ (2 : ℕ))) +
      2 * ENNReal.ofReal (bound * radius ^ (1 + beta) / volume.real (ball center radius)) *
        ∫⁻ point in ball center radius, ENNReal.ofReal (function point ^ (2 : ℕ)) :=
      add_le_add (by simpa only [mean,factor,kernelBound,mul_assoc] using mul_le_mul_right hoscillation 2) hmeanTerm
    _ = _ := by dsimp only [factor, kernelBound]; ac_rfl

end

end JSPPenrose
