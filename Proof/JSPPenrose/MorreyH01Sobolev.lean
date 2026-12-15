module

public import JSPPenrose.MorreyPotentialMoment
public import JSPPenrose.WeightedH01PowerTrace
public import JSPPenrose.SquaredMeanBound
public import JSPPenrose.H01BallPoincare
public import EllipticPdes.Embedding.RayIntegral

/-! A weighted Sobolev inequality above exponent two for the actual H01 space. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set EllipticPdes
open scoped Topology ENNReal RealInnerProductSpace

theorem h01_morrey_sobolev_bound_with_constant
    (center : EuclideanSpace ℝ (Fin 3)) (radius commonRadius bound beta epsilon power : ℝ)
    (hradius : 0 < radius) (hsmall : 2 * radius ≤ commonRadius) (hbound : 0 ≤ bound)
    (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon < 1) (hgap : epsilon < beta)
    (hpower : 0 < power) (hpowerGap : power < 2 + 2 * beta / (1 + epsilon)) :
    let rowBound := ((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
      (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)
    let farCoefficient := 4 * rowBound
    let nearCoefficient := 16 * (Real.pi * 4 / 3) * bound /
      ((1 - (1 / 2 : ℝ) ^ epsilon) * (1 - (1 / 2 : ℝ) ^ (beta - epsilon)))
    let tailExponent := 2 + 2 * beta / (1 + epsilon)
    let tailConstant := 4 * nearCoefficient * farCoefficient ^ (beta / (1 + epsilon))
    let threshold := Real.sqrt (farCoefficient * radius ^ (-(1 + epsilon)))
    let massBound := bound * radius ^ (1 + beta)
    let momentConstant := threshold ^ power * massBound +
      power * tailConstant * threshold ^ (power - tailExponent) / (tailExponent - power)
    let volumeBall := volume.real (ball center radius)
    let factor := (2 * radius) ^ (3 : ℕ) / (3 * volumeBall)
    let meanBound := Real.sqrt (volumeBall⁻¹ * (2 * radius ^ (2 : ℕ)))
    let constant := (2 : ℝ) ^ power *
      (factor ^ power * momentConstant + meanBound ^ power * massBound)
    0 ≤ constant ∧
      ∀ (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure],
        measure ≪ volume →
        (∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
          measure (closedBall point size) ≤ ENNReal.ofReal (bound * size ^ (1 + beta))) →
        ∀ function : H1Graph.H01 volume (ball center radius),
          (∫⁻ point in ball center radius,
            ENNReal.ofReal (‖H1Graph.fnL function.val point‖ ^ power) ∂measure) ≤
              ENNReal.ofReal (constant * ‖function.val‖ ^ power) := by
  let rowBound := ((2 : ℝ) ^ (3 - epsilon) * (Real.pi * 4 / 3) *
    (2 * radius) ^ epsilon) / (1 - (1 / 2 : ℝ) ^ epsilon)
  let farCoefficient := 4 * rowBound
  let nearCoefficient := 16 * (Real.pi * 4 / 3) * bound /
    ((1 - (1 / 2 : ℝ) ^ epsilon) * (1 - (1 / 2 : ℝ) ^ (beta - epsilon)))
  let tailExponent := 2 + 2 * beta / (1 + epsilon)
  let tailConstant := 4 * nearCoefficient * farCoefficient ^ (beta / (1 + epsilon))
  let threshold := Real.sqrt (farCoefficient * radius ^ (-(1 + epsilon)))
  let massBound := bound * radius ^ (1 + beta)
  let momentConstant := threshold ^ power * massBound +
    power * tailConstant * threshold ^ (power - tailExponent) / (tailExponent - power)
  obtain ⟨hmomentConstant, hmoment⟩ :=
    normalized_riesz_potential_moment_bound_with_constant center radius commonRadius bound beta epsilon
      power hradius hsmall hbound hepsilon hepsilonSmall hgap hpower hpowerGap
  let volumeBall := volume.real (ball center radius)
  let factor := (2 * radius) ^ (3 : ℕ) / (3 * volumeBall)
  let meanBound := Real.sqrt (volumeBall⁻¹ * (2 * radius ^ (2 : ℕ)))
  let constant := (2 : ℝ) ^ power *
    (factor ^ power * momentConstant + meanBound ^ power * massBound)
  have hvolume : 0 < volumeBall :=
    ENNReal.toReal_pos (measure_ball_pos volume center hradius).ne' measure_ball_lt_top.ne
  have hfactor : 0 ≤ factor := by dsimp only [factor]; positivity
  have hmeanBound : 0 ≤ meanBound := Real.sqrt_nonneg _
  have hmassBound : 0 ≤ massBound := by dsimp only [massBound]; positivity
  have hconstant : 0 ≤ constant := by dsimp only [constant]; positivity
  refine ⟨hconstant, ?_⟩
  intro measure hfinite habsolutelyContinuous hmorrey function
  apply h01_power_trace_bound_of_smooth_bound (measure.restrict (ball center radius))
    (habsolutelyContinuous.restrict _) constant power hpower
  intro outerTest
  apply smooth_power_trace_bound_of_normalized_bound (test:=outerTest) (measure.restrict (ball center radius))
    (habsolutelyContinuous.restrict _) constant power hconstant hpower
  intro test hnorm
  let graph := H1Graph.testGraphₗ volume (ball center radius) test
  let mean := ⨍ point in ball center radius, (test : EuclideanSpace ℝ (Fin 3) → ℝ) point
  let potential := fun point : EuclideanSpace ℝ (Fin 3) =>
    ∫⁻ other in ball center radius, ENNReal.ofReal ‖fderiv ℝ (test : EuclideanSpace ℝ (Fin 3) → ℝ) other‖ *
      ENNReal.ofReal ((dist point other) ^ (-2 : ℝ))
  have hgradientContinuous : Continuous (fderiv ℝ (test : EuclideanSpace ℝ (Fin 3) → ℝ)) :=
    test.property.1.continuous_fderiv (by simp)
  have hpotentialMeasurable : Measurable potential :=
    (((hgradientContinuous.norm.measurable.ennreal_ofReal).comp measurable_snd).mul
      (((continuous_fst.dist continuous_snd).measurable.pow measurable_const).ennreal_ofReal)).lintegral_prod_right
  have hgradientIntegral : (∫⁻ point in ball center radius,
      ENNReal.ofReal (‖fderiv ℝ (test : EuclideanSpace ℝ (Fin 3) → ℝ) point‖ ^ (2 : ℕ))) =
      ENNReal.ofReal (‖H1Graph.gradL graph‖ ^ (2 : ℕ)) := by
    have hmem : MemLp (fderiv ℝ (test : EuclideanSpace ℝ (Fin 3) → ℝ)) 2 (volume.restrict (ball center radius)) :=
      hgradientContinuous.memLp_of_hasCompactSupport (test.property.2.1.fderiv ℝ)
    rw [← ofReal_integral_eq_lintegral_ofReal (hmem.integrable_norm_pow (by norm_num))
      (Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1
    rw [H1Graph.norm_sq_gradL_testGraphₗ]
    apply integral_congr_ae
    exact Eventually.of_forall fun point => by
      change ‖fderiv ℝ (test : EuclideanSpace ℝ (Fin 3) → ℝ) point‖ ^ (2 : ℕ) =
        ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
          (fderiv ℝ (test : EuclideanSpace ℝ (Fin 3) → ℝ) point)‖ ^ (2 : ℕ)
      rw [LinearIsometryEquiv.norm_map]
  have hgradientNorm : ‖H1Graph.gradL graph‖ ≤ 1 :=
    (H1Graph.norm_gradL_le graph).trans hnorm
  have hgradientEnergy : (∫⁻ point in ball center radius,
      (ENNReal.ofReal ‖fderiv ℝ (test : EuclideanSpace ℝ (Fin 3) → ℝ) point‖) ^ (2 : ℕ)) ≤ 1 := by
    simp_rw [← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hgradientIntegral]
    apply ENNReal.ofReal_le_one.mpr
    nlinarith [norm_nonneg (H1Graph.gradL graph)]
  have hpotentialMoment := hmoment measure hmorrey
    (fun point => ENNReal.ofReal ‖fderiv ℝ (test : EuclideanSpace ℝ (Fin 3) → ℝ) point‖)
    hgradientContinuous.norm.measurable.ennreal_ofReal hgradientEnergy
  letI : IsFiniteMeasure (volume.restrict (ball center radius)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hvolumeRestrict : (volume.restrict (ball center radius)).real univ = volumeBall := by
    simp only [measureReal_def, Measure.restrict_apply_univ, volumeBall]
  have htestMem : MemLp (test : EuclideanSpace ℝ (Fin 3) → ℝ) 2
      (volume.restrict (ball center radius)) := memLp_of_mem test.property
  have hmeanSquare : mean ^ (2 : ℕ) ≤ volumeBall⁻¹ * (2 * radius ^ (2 : ℕ)) := by
    have h := sq_average_le_integral_sq (volume.restrict (ball center radius))
      (test : EuclideanSpace ℝ (Fin 3) → ℝ) htestMem (by rwa [hvolumeRestrict])
    rw [hvolumeRestrict, ← H1Graph.norm_sq_fnL_testGraphₗ] at h
    have hpoincare := h01_ball_poincare center radius
      ⟨graph, H1Graph.testGraphₗ_mem_H01 test⟩
    have hgradientSquare : ‖H1Graph.gradL graph‖ ^ (2 : ℕ) ≤ 1 := by
      nlinarith [norm_nonneg (H1Graph.gradL graph)]
    have hvalueSquare : ‖H1Graph.fnL graph‖ ^ (2 : ℕ) ≤ 2 * radius ^ (2 : ℕ) := by
      exact hpoincare.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hgradientSquare (by positivity : 0 ≤ 2 * radius ^ (2 : ℕ)))
    exact h.trans (mul_le_mul_of_nonneg_left hvalueSquare (inv_nonneg.mpr hvolume.le))
  have hmean : ‖mean‖ ≤ meanBound := by
    have hsquare := Real.sq_sqrt
      (mul_nonneg (inv_nonneg.mpr hvolume.le) (by positivity : 0 ≤ 2 * radius ^ (2 : ℕ)))
    dsimp only [meanBound]
    rw [← sq_abs mean] at hmeanSquare
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg mean, Real.sqrt_nonneg (volumeBall⁻¹ * (2 * radius ^ (2 : ℕ)))]
  have hpoint (point : EuclideanSpace ℝ (Fin 3)) (hpoint : point ∈ ball center radius) :
      ENNReal.ofReal ‖(test : EuclideanSpace ℝ (Fin 3) → ℝ) point‖ ≤ ENNReal.ofReal factor * potential point +
        ENNReal.ofReal meanBound := by
    have hsubset : ball center radius ⊆ ball point (2 * radius) := by
      intro other hother
      apply mem_ball.mpr
      have hdistance : dist center point < radius := by
        simpa only [mem_ball, dist_comm] using hpoint
      exact (dist_triangle other center point).trans_lt (by linarith [mem_ball.mp hother])
    have hint := EllipticPdes.Embedding.riesz_potential_integrableOn
      (μ := volume) (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
      test.property.1 (by norm_num : 0 < 3) center point hradius hpoint
    have hosc := EllipticPdes.Embedding.oscillation_le_potential_convex
      (μ := volume) (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3)
      test.property.1 (by norm_num : 0 < 3) point measurableSet_ball (convex_ball center radius)
      hpoint (measure_ball_pos volume center hradius).ne' measure_ball_lt_top.ne
      (by positivity : 0 < 2 * radius) hsubset hint
    have hkernel (other : EuclideanSpace ℝ (Fin 3)) :
        ‖fderiv ℝ (test : EuclideanSpace ℝ (Fin 3) → ℝ) other‖ / dist point other ^ (3 - 1 : ℕ) =
          ‖fderiv ℝ (test : EuclideanSpace ℝ (Fin 3) → ℝ) other‖ * (dist point other) ^ (-2 : ℝ) := by
      simp only [show (3 - 1 : ℕ) = 2 by norm_num,
        Real.rpow_neg dist_nonneg, Real.rpow_two, div_eq_mul_inv]
    have hintProduct := hint.congr (Eventually.of_forall hkernel)
    have hpotential : ENNReal.ofReal
        (∫ other in ball center radius, ‖fderiv ℝ (test : EuclideanSpace ℝ (Fin 3) → ℝ) other‖ /
          dist point other ^ (3 - 1 : ℕ)) = potential point := by
      simp_rw [hkernel]
      rw [ofReal_integral_eq_lintegral_ofReal hintProduct
        (Eventually.of_forall fun other =>
          mul_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _))]
      exact lintegral_congr fun other => ENNReal.ofReal_mul (norm_nonneg _)
    have htriangle : ‖(test : EuclideanSpace ℝ (Fin 3) → ℝ) point‖ ≤ ‖(test : EuclideanSpace ℝ (Fin 3) → ℝ) point - mean‖ + ‖mean‖ := by
      simpa only [sub_add_cancel] using norm_add_le ((test : EuclideanSpace ℝ (Fin 3) → ℝ) point - mean) mean
    calc
      _ ≤ ENNReal.ofReal (‖(test : EuclideanSpace ℝ (Fin 3) → ℝ) point - mean‖ + ‖mean‖) := ENNReal.ofReal_le_ofReal htriangle
      _ = ENNReal.ofReal ‖(test : EuclideanSpace ℝ (Fin 3) → ℝ) point - mean‖ + ENNReal.ofReal ‖mean‖ :=
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
      _ ≤ ENNReal.ofReal factor * potential point + ENNReal.ofReal meanBound := by
        apply add_le_add _ (ENNReal.ofReal_le_ofReal hmean)
        have h := ENNReal.ofReal_le_ofReal hosc
        change ENNReal.ofReal ‖(test : EuclideanSpace ℝ (Fin 3) → ℝ) point - mean‖ ≤ ENNReal.ofReal (factor * ∫ z in ball center radius, ‖fderiv ℝ (test : EuclideanSpace ℝ (Fin 3) → ℝ) z‖ / dist point z ^ (3-1:ℕ)) at h
        rwa [ENNReal.ofReal_mul hfactor,hpotential] at h
  have hmass : measure (ball center radius) ≤ ENNReal.ofReal massBound :=
    (measure_mono ball_subset_closedBall).trans
      (hmorrey center (mem_ball_self hradius) radius hradius (by linarith))
  have htwoPower : (2 : ℝ≥0∞) ^ power = ENNReal.ofReal ((2 : ℝ) ^ power) := by
    simpa only [ENNReal.ofReal_ofNat] using
      (ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpower.le)
  have hfactorPower : (ENNReal.ofReal factor) ^ power = ENNReal.ofReal (factor ^ power) :=
    ENNReal.ofReal_rpow_of_nonneg hfactor hpower.le
  calc
    _ ≤ ∫⁻ point in ball center radius,
        (2 : ℝ≥0∞) ^ power *
          ((ENNReal.ofReal factor) ^ power * potential point ^ power +
            (ENNReal.ofReal meanBound) ^ power) ∂measure := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with point hp
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpower.le]
      exact (ENNReal.rpow_le_rpow (hpoint point hp) hpower.le).trans (by
        simpa only [ENNReal.mul_rpow_of_nonneg _ _ hpower.le] using
          ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow
            (ENNReal.ofReal factor * potential point) (ENNReal.ofReal meanBound) hpower.le)
    _ = (2 : ℝ≥0∞) ^ power *
        ((ENNReal.ofReal factor) ^ power *
            (∫⁻ point in ball center radius, potential point ^ power ∂measure) +
          (ENNReal.ofReal meanBound) ^ power * measure (ball center radius)) := by
      rw [lintegral_const_mul' _ _ (by rw [htwoPower]; exact ENNReal.ofReal_ne_top),
        lintegral_add_left (f:=fun x => (ENNReal.ofReal factor)^power * potential x ^ power)
          (measurable_const.mul (hpotentialMeasurable.pow_const power)),
        lintegral_const_mul' _ _ (by rw [hfactorPower]; exact ENNReal.ofReal_ne_top),
        lintegral_const, Measure.restrict_apply_univ]
    _ ≤ (2 : ℝ≥0∞) ^ power *
        ((ENNReal.ofReal factor) ^ power * ENNReal.ofReal momentConstant +
          (ENNReal.ofReal meanBound) ^ power * ENNReal.ofReal massBound) :=
      mul_le_mul_right (add_le_add (mul_le_mul_right hpotentialMoment _)
        (mul_le_mul_right hmass _)) _
    _ = ENNReal.ofReal constant := by
      change 0 ≤ momentConstant at hmomentConstant
      change _ = ENNReal.ofReal ((2 : ℝ)^power * (factor^power * momentConstant + meanBound^power * massBound))
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) _),
        ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hfactor _) hmomentConstant)
          (mul_nonneg (Real.rpow_nonneg hmeanBound _) hmassBound),
        ENNReal.ofReal_mul (Real.rpow_nonneg hfactor _), ENNReal.ofReal_mul (Real.rpow_nonneg hmeanBound _),
        htwoPower, hfactorPower, ENNReal.ofReal_rpow_of_nonneg hmeanBound hpower.le]

theorem exists_h01_morrey_sobolev_bound
    (center : EuclideanSpace ℝ (Fin 3)) (radius commonRadius bound beta epsilon power : ℝ)
    (hradius : 0 < radius) (hsmall : 2 * radius ≤ commonRadius) (hbound : 0 ≤ bound)
    (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon < 1) (hgap : epsilon < beta)
    (hpower : 0 < power) (hpowerGap : power < 2 + 2 * beta / (1 + epsilon)) :
    ∃ constant ≥ 0,
      ∀ (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure],
        measure ≪ volume →
        (∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
          measure (closedBall point size) ≤ ENNReal.ofReal (bound * size ^ (1 + beta))) →
        ∀ function : H1Graph.H01 volume (ball center radius),
          (∫⁻ point in ball center radius,
            ENNReal.ofReal (‖H1Graph.fnL function.val point‖ ^ power) ∂measure) ≤
              ENNReal.ofReal (constant * ‖function.val‖ ^ power) := by
  have h := h01_morrey_sobolev_bound_with_constant center radius commonRadius bound beta epsilon
    power hradius hsmall hbound hepsilon hepsilonSmall hgap hpower hpowerGap
  exact ⟨_, h.1, h.2⟩

theorem exists_h01_morrey_gradient_sobolev_bound
    (center : EuclideanSpace ℝ (Fin 3)) (radius commonRadius bound beta epsilon power : ℝ)
    (hradius : 0 < radius) (hsmall : 2 * radius ≤ commonRadius) (hbound : 0 ≤ bound)
    (hepsilon : 0 < epsilon) (hepsilonSmall : epsilon < 1) (hgap : epsilon < beta)
    (hpower : 0 < power) (hpowerGap : power < 2 + 2 * beta / (1 + epsilon)) :
    ∃ constant ≥ 0,
      ∀ (measure : Measure (EuclideanSpace ℝ (Fin 3))) [SFinite measure],
        measure ≪ volume →
        (∀ point ∈ ball center radius, ∀ size : ℝ, 0 < size → size ≤ commonRadius →
          measure (closedBall point size) ≤ ENNReal.ofReal (bound * size ^ (1 + beta))) →
        ∀ function : H1Graph.H01 volume (ball center radius),
          (∫⁻ point in ball center radius,
            ENNReal.ofReal (‖H1Graph.fnL function.val point‖ ^ power) ∂measure) ≤
              ENNReal.ofReal (constant * ‖H1Graph.gradL function.val‖ ^ power) := by
  obtain ⟨constant, hconstant, hboundSobolev⟩ := exists_h01_morrey_sobolev_bound center radius
    commonRadius bound beta epsilon power hradius hsmall hbound hepsilon hepsilonSmall hgap
    hpower hpowerGap
  let normFactor := Real.sqrt (1 + 2 * radius ^ (2 : ℕ))
  have hnormFactor : 0 ≤ normFactor := Real.sqrt_nonneg _
  refine ⟨constant * normFactor ^ power,
    mul_nonneg hconstant (Real.rpow_nonneg hnormFactor _), ?_⟩
  intro measure hfinite habsolutelyContinuous hmorrey function
  have hpoincare := h01_ball_poincare center radius function
  have hnormSq := H1Graph.norm_sq_eq function.val
  have hnormFactorSq : normFactor ^ (2 : ℕ) = 1 + 2 * radius ^ (2 : ℕ) :=
    Real.sq_sqrt (by positivity)
  have hscaledFactor := congrArg
    (fun value : ℝ => value * ‖H1Graph.gradL function.val‖ ^ (2 : ℕ)) hnormFactorSq
  have hnorm : ‖function.val‖ ≤ normFactor * ‖H1Graph.gradL function.val‖ := by
    nlinarith [norm_nonneg function.val, norm_nonneg (H1Graph.gradL function.val),
      mul_nonneg hnormFactor (norm_nonneg (H1Graph.gradL function.val))]
  apply (hboundSobolev measure habsolutelyContinuous hmorrey function).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ constant * (normFactor * ‖H1Graph.gradL function.val‖) ^ power :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnorm hpower.le) hconstant
    _ = _ := by rw [Real.mul_rpow hnormFactor (norm_nonneg _)]; ring

end

end JSPPenrose
