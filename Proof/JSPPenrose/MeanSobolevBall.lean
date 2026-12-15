module

public import JSPPenrose.MeanPoincareBall
public import EllipticPdes.Embedding.WeakSobolev

/-! The mean-subtracted Sobolev estimate from L^(6/5) to L2 in three dimensions. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

private theorem continuous_memLp_ball
    {F : Type*} [NormedAddCommGroup F] {function : SpatialPoint → F}
    (hfunction : Continuous function) (center : SpatialPoint) (radius : ℝ) (exponent : ℝ≥0∞) :
    MemLp function exponent (volume.restrict (ball center radius)) := by
  letI : IsFiniteMeasure (volume.restrict (ball center radius)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨bound, hbound⟩ := (isCompact_closedBall center radius).exists_bound_of_continuousOn
    hfunction.continuousOn
  exact MemLp.of_bound hfunction.aestronglyMeasurable bound
    ((ae_restrict_mem measurableSet_ball).mono fun point hpoint =>
      hbound point (ball_subset_closedBall hpoint))

private theorem eLpNorm_affine_ball (function : SpatialPoint → ℝ) (center : SpatialPoint)
    {scale : ℝ} (hscale : 0 < scale) (radius : ℝ) (exponent : ℝ≥0∞) (hfinite : exponent ≠ ∞)
    (hmeasurable : AEStronglyMeasurable function (volume.restrict (ball center (scale * radius)))) :
    eLpNorm (fun point => function (center + scale • point)) exponent
        (volume.restrict (ball (0 : SpatialPoint) radius)) =
      ENNReal.ofReal ((scale ^ 3)⁻¹) ^ (1 / exponent.toReal) *
        eLpNorm function exponent (volume.restrict (ball center (scale * radius))) := by
  let affine : SpatialPoint → SpatialPoint := fun point => center + scale • point
  have hembedding : MeasurableEmbedding affine :=
    (measurableEmbedding_addLeft center).comp (measurableEmbedding_const_smul₀ hscale.ne')
  have hpreimage : affine ⁻¹' ball center (scale * radius) = ball (0 : SpatialPoint) radius := by
    ext point
    simp only [affine, mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hscale, sub_zero]
    exact mul_lt_mul_iff_right₀ hscale
  have hmapVolume : Measure.map affine volume = ENNReal.ofReal ((scale ^ 3)⁻¹) • volume := by
    change Measure.map ((fun point : SpatialPoint => center + point) ∘
      (fun point : SpatialPoint => scale • point)) volume = _
    rw [← Measure.map_map
      (g := fun point : SpatialPoint => center + point)
      (f := fun point : SpatialPoint => scale • point)
      (by fun_prop) (by fun_prop), Measure.map_addHaar_smul volume hscale.ne', Measure.map_smul,
      (measurePreserving_add_left volume center).map_eq]
    · simp only [SpatialPoint, SpatialIndex, finrank_euclideanSpace_fin,
        abs_of_pos (inv_pos.mpr (pow_pos hscale 3))]
    · exact (measurable_const.add measurable_id).aemeasurable
  have hmap : Measure.map affine (volume.restrict (ball (0 : SpatialPoint) radius)) =
      ENNReal.ofReal ((scale ^ 3)⁻¹) • volume.restrict (ball center (scale * radius)) := by
    rw [← hpreimage, ← hembedding.restrict_map, hmapVolume, Measure.restrict_smul]
  change eLpNorm (function ∘ affine) exponent (volume.restrict (ball (0 : SpatialPoint) radius)) = _
  rw [← hembedding.eLpNorm_map_measure, hmap]
  simpa only [ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul] using
    eLpNorm_smul_measure_of_ne_top hfinite function _ hmeasurable

private theorem average_affine_ball (function : SpatialPoint → ℝ) (center : SpatialPoint)
    {scale : ℝ} (hscale : 0 < scale) (radius : ℝ) :
    (⨍ point in ball (0 : SpatialPoint) radius, function (center + scale • point)) =
      ⨍ point in ball center (scale * radius), function point := by
  have hintegral := integral_ball_affine_rescale function center hscale radius
  have hvolume := volume_ball_affine_rescale center hscale radius
  rw [setAverage_eq, setAverage_eq, hintegral]
  have hvolumeReal : volume.real (ball center (scale * radius)) =
      scale ^ 3 * volume.real (ball (0 : SpatialPoint) radius) := by
    rw [measureReal_def, hvolume, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hscale.le]
    rfl
  rw [hvolumeReal, mul_inv_rev]
  simp only [smul_eq_mul]
  ring

private theorem exists_mean_sobolev_unitBall_constant :
    ∃ constant > (0 : ℝ), ∀ (function : SpatialPoint → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) function →
      eLpNorm (fun point => function point -
          ⨍ other in ball (0 : SpatialPoint) 2, function other) 2
            (volume.restrict (ball (0 : SpatialPoint) 1)) ≤
        ENNReal.ofReal constant * eLpNorm (fderiv ℝ function) (6 / 5)
          (volume.restrict (ball (0 : SpatialPoint) 2)) := by
  obtain ⟨poincare, hpoincare, hmean⟩ := exists_mean_poincare_ball_constant
  have hsmallExponent : (1 : ℝ≥0) ≤ 6 / 5 := by
    apply NNReal.coe_le_coe.mp
    norm_num [NNReal.coe_div]
  have hsmallExponentENN : (1 : ℝ≥0∞) ≤ 6 / 5 := by
    apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by norm_num) (by norm_num))).mp
    norm_num [ENNReal.toReal_div]
  have hsmallExponentFinite : (6 / 5 : ℝ≥0∞) ≠ ∞ :=
    ENNReal.div_ne_top (by norm_num) (by norm_num)
  obtain ⟨sobolev, hsobolev⟩ := EllipticPdes.Embedding.exists_eLpNorm_le_of_hasWeakFDerivOn_ball
    (E := SpatialPoint) (F := ℝ) (μ := volume) (d := 3) finrank_euclideanSpace_fin
    (by norm_num) (0 : SpatialPoint) (p := (6 / 5 : ℝ≥0)) (p' := 2)
    hsmallExponent (by norm_num) (r := 1) (R := 2) (by norm_num)
  refine ⟨(sobolev : ℝ) * (2 * poincare + 1) + 1, by positivity, ?_⟩
  intro function hfunction
  let shifted : SpatialPoint → ℝ := fun point => function point -
    ⨍ other in ball (0 : SpatialPoint) 2, function other
  have hshifted : ContDiff ℝ (⊤ : ℕ∞) shifted := hfunction.sub contDiff_const
  have hshiftedDerivative : fderiv ℝ shifted = fderiv ℝ function := by
    funext point
    exact fderiv_sub_const _
  have hweak := EllipticPdes.hasWeakFDerivOn_fderiv
    (Ω := ⟨ball (0 : SpatialPoint) 2, isOpen_ball⟩) (μ := volume)
    (hshifted.of_le (by simp)).contDiffOn
  rw [hshiftedDerivative] at hweak
  have hbound := (hsobolev shifted (fderiv ℝ function)
    (continuous_memLp_ball hshifted.continuous _ _ _)
    (continuous_memLp_ball (hfunction.continuous_fderiv (by simp)) _ _ _) hweak).2
  have hmeanBound := hmean function hfunction (0 : SpatialPoint) (radius := 2)
    (by norm_num) (6 / 5) hsmallExponentENN hsmallExponentFinite
  calc
    _ ≤ (sobolev : ℝ≥0∞) * (eLpNorm shifted (6 / 5) (volume.restrict (ball (0 : SpatialPoint) 2)) +
        eLpNorm (fderiv ℝ function) (6 / 5) (volume.restrict (ball (0 : SpatialPoint) 2))) := by
          simpa only [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat] using hbound
    _ ≤ (sobolev : ℝ≥0∞) * (ENNReal.ofReal (poincare * 2) + 1) *
        eLpNorm (fderiv ℝ function) (6 / 5) (volume.restrict (ball (0 : SpatialPoint) 2)) := by
          calc
            _ ≤ (sobolev : ℝ≥0∞) * (ENNReal.ofReal (poincare * 2) *
                eLpNorm (fderiv ℝ function) (6 / 5) (volume.restrict (ball (0 : SpatialPoint) 2)) +
                eLpNorm (fderiv ℝ function) (6 / 5) (volume.restrict (ball (0 : SpatialPoint) 2))) :=
              mul_le_mul' le_rfl (add_le_add hmeanBound le_rfl)
            _ = _ := by simp only [mul_add, add_mul, one_mul, mul_one, mul_assoc]
    _ ≤ _ := mul_le_mul_left (by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (by positivity) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sobolev.coe_nonneg]) _

theorem exists_mean_sobolev_ball_constant :
    ∃ constant > (0 : ℝ), ∀ (function : SpatialPoint → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) function → ∀ (center : SpatialPoint) {radius : ℝ}, 0 < radius →
      eLpNorm (fun point => function point -
          ⨍ other in ball center (2 * radius), function other) 2
            (volume.restrict (ball center radius)) ≤
        ENNReal.ofReal constant * eLpNorm (fderiv ℝ function) (6 / 5)
          (volume.restrict (ball center (2 * radius))) := by
  obtain ⟨constant, hconstant, hunit⟩ := exists_mean_sobolev_unitBall_constant
  refine ⟨constant, hconstant, ?_⟩
  intro function hfunction center radius hradius
  let affine : SpatialPoint → SpatialPoint := fun point => center + radius • point
  let pulled : SpatialPoint → ℝ := function ∘ affine
  have haffine : ContDiff ℝ (⊤ : ℕ∞) affine := by
    have hsmul : ContDiff ℝ (⊤ : ℕ∞) (fun point : SpatialPoint => radius • point) :=
      contDiff_id.const_smul radius
    change ContDiff ℝ (⊤ : ℕ∞) (fun point : SpatialPoint => center + radius • point)
    exact contDiff_const.add hsmul
  have hpulled : ContDiff ℝ (⊤ : ℕ∞) pulled := hfunction.comp haffine
  have hderivative (point : SpatialPoint) :
      fderiv ℝ pulled point = radius • fderiv ℝ function (affine point) := by
    have houter := ((hfunction.differentiable (by simp)) (affine point)).hasFDerivAt
    have hinner : HasFDerivAt affine (radius • ContinuousLinearMap.id ℝ SpatialPoint) point := by
      simpa only [affine, Pi.smul_apply, id_eq] using
        (((hasFDerivAt_id point).const_smul radius).const_add center)
    have h := houter.comp point hinner
    have hlinear : (fderiv ℝ function (affine point)).comp
        (radius • ContinuousLinearMap.id ℝ SpatialPoint) =
        radius • fderiv ℝ function (affine point) := by
      ext vector
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
    exact h.fderiv.trans hlinear
  have hnormDerivative : (fun point => ‖fderiv ℝ pulled point‖) =
      radius • (fun point => ‖fderiv ℝ function (affine point)‖) := by
    funext point
    simp only [hderivative, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hradius, smul_eq_mul]
  have hmean := average_affine_ball function center hradius 2
  have hvalue := eLpNorm_affine_unitBall
    (fun point => function point - ⨍ other in ball center (2 * radius), function other)
    center hradius 2 (by norm_num)
    (hfunction.continuous.sub continuous_const).aestronglyMeasurable
  have hgradient := eLpNorm_affine_ball (fun point => ‖fderiv ℝ function point‖)
    center hradius 2 (6 / 5) (ENNReal.div_ne_top (by norm_num) (by norm_num))
    (hfunction.continuous_fderiv (by simp)).norm.aestronglyMeasurable
  have hunitBound := hunit pulled hpulled
  have hpulledMean : (⨍ other in ball (0 : SpatialPoint) 2, pulled other) =
      ⨍ other in ball center (2 * radius), function other := by
    simpa only [pulled, affine, Function.comp_apply, mul_comm radius 2] using hmean
  simp only [hpulledMean] at hunitBound
  change eLpNorm (fun point => function (center + radius • point) -
      ⨍ other in ball center (2 * radius), function other) 2 _ ≤ _ at hunitBound
  have hscaledGradient : eLpNorm (fderiv ℝ pulled) (6 / 5)
      (volume.restrict (ball (0 : SpatialPoint) 2)) =
      ENNReal.ofReal radius * (ENNReal.ofReal ((radius ^ 3)⁻¹) ^ (1 / (6 / 5 : ℝ)) *
        eLpNorm (fderiv ℝ function) (6 / 5) (volume.restrict (ball center (2 * radius)))) := by
    rw [← eLpNorm_norm _ (hpulled.continuous_fderiv (by simp)).aestronglyMeasurable,
      hnormDerivative, eLpNorm_const_smul, Real.enorm_eq_ofReal hradius.le, hgradient,
      eLpNorm_norm _ (hfunction.continuous_fderiv (by simp)).aestronglyMeasurable]
    norm_num only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
    rw [mul_comm radius 2]
  rw [hvalue, hscaledGradient] at hunitBound
  let weight : ℝ≥0∞ := ENNReal.ofReal ((radius ^ 3)⁻¹) ^ (1 / 2 : ℝ)
  have hweightPositive : 0 < weight :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hradius 3))) ENNReal.ofReal_ne_top
  have hweightFinite : weight ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hscale : ENNReal.ofReal radius * ENNReal.ofReal ((radius ^ 3)⁻¹) ^ (1 / (6 / 5 : ℝ)) = weight := by
    have hbase : ENNReal.ofReal ((radius ^ 3)⁻¹) = ENNReal.ofReal radius ^ (-3 : ℝ) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_ofNat, ENNReal.ofReal_inv_of_pos (pow_pos hradius 3),
        ENNReal.ofReal_pow hradius.le]
    calc
      ENNReal.ofReal radius * ENNReal.ofReal ((radius ^ 3)⁻¹) ^ (1 / (6 / 5 : ℝ)) =
          ENNReal.ofReal radius * (ENNReal.ofReal radius ^ (-3 : ℝ)) ^ (1 / (6 / 5 : ℝ)) := by
        rw [hbase]
      _ = ENNReal.ofReal radius * ENNReal.ofReal radius ^ (-5 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul]
        norm_num
      _ =
          ENNReal.ofReal radius ^ (1 : ℝ) * ENNReal.ofReal radius ^ (-5 / 2 : ℝ) := by
        rw [ENNReal.rpow_one]
      _ = ENNReal.ofReal radius ^ ((1 : ℝ) + -5 / 2) :=
        (ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hradius).ne' ENNReal.ofReal_ne_top).symm
      _ = (ENNReal.ofReal radius ^ (-3 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul]
        congr 1
        norm_num
      _ = weight := by
        dsimp only [weight]
        rw [hbase]
  apply (ENNReal.mul_le_mul_iff_right hweightPositive.ne' hweightFinite).mp
  calc
    _ ≤ ENNReal.ofReal constant * (ENNReal.ofReal radius *
        (ENNReal.ofReal ((radius ^ 3)⁻¹) ^ (1 / (6 / 5 : ℝ)) *
          eLpNorm (fderiv ℝ function) (6 / 5) (volume.restrict (ball center (2 * radius))))) := by
      simpa only [ENNReal.toReal_ofNat, ENNReal.toReal_div, mul_comm radius 2] using hunitBound
    _ = ENNReal.ofReal constant * ((ENNReal.ofReal radius *
        ENNReal.ofReal ((radius ^ 3)⁻¹) ^ (1 / (6 / 5 : ℝ))) *
          eLpNorm (fderiv ℝ function) (6 / 5) (volume.restrict (ball center (2 * radius)))) := by
      ac_rfl
    _ = _ := by rw [hscale]; ac_rfl

end JSPPenrose
