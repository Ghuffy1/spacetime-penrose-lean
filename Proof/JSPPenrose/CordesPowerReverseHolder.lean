module

public import JSPPenrose.CordesReverseHolder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Normalizing the actual Cordes energy estimate for the shifted Hessian magnitude. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.CompactFlatHessian

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal BigOperators Topology

private theorem integrableOn_ball_of_continuous
    {function : SpatialPoint → ℝ} (hfunction : Continuous function)
    (center : SpatialPoint) (radius : ℝ) : IntegrableOn function (ball center radius) :=
  hfunction.continuousOn.integrableOn_of_subset_isCompact (isCompact_closedBall center radius)
    measurableSet_ball ball_subset_closedBall measure_ball_lt_top.ne

private theorem volume_ball_scaled (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (scale : ℝ) (hscale : 0 ≤ scale) :
    volume.real (ball center (scale * radius)) =
      scale ^ 3 * radius ^ 3 * volume.real (ball (0 : SpatialPoint) 1) := by
  by_cases hpositive : 0 < scale
  · have h := congrArg ENNReal.toReal
      (volume_ball_affine_rescale center (mul_pos hpositive hradius) 1)
    simpa only [mul_one, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (mul_nonneg hscale hradius.le), mul_pow, mul_assoc] using h
  · have hzero : scale = 0 := le_antisymm (le_of_not_gt hpositive) hscale
    simp [hzero]

private theorem shifted_power_lower_bound
    (function : SpatialPoint → ℝ) (hcontinuous : Continuous function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (sourceBound : ℝ) (hsource : 0 ≤ sourceBound)
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius) :
    sourceBound ^ 2 ≤
      (⨍ point in ball center radius, (function point + sourceBound) ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) := by
  let powered := fun point => (function point + sourceBound) ^ (6 / 5 : ℝ)
  have hpowered : Continuous powered :=
    (hcontinuous.add continuous_const).rpow_const (fun _ => Or.inr (by norm_num))
  have hvolume : 0 < volume.real (ball center radius) :=
    ENNReal.toReal_pos (measure_ball_pos (μ := volume) center hradius).ne' measure_ball_lt_top.ne
  have hlower : sourceBound ^ (6 / 5 : ℝ) * volume.real (ball center radius) ≤
      ∫ point in ball center radius, powered point := by
    calc
      _ = ∫ _ in ball center radius, sourceBound ^ (6 / 5 : ℝ) := by
        rw [setIntegral_const]
        simp only [smul_eq_mul, mul_comm]
      _ ≤ _ := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        (integrableOn_ball_of_continuous hpowered center radius) measurableSet_ball
        (fun point _ => Real.rpow_le_rpow hsource (le_add_of_nonneg_left (hnonnegative point)) (by norm_num))
  have hmean : sourceBound ^ (6 / 5 : ℝ) ≤ ⨍ point in ball center radius, powered point := by
    rw [setAverage_eq]
    change sourceBound ^ (6 / 5 : ℝ) ≤ (volume.real (ball center radius))⁻¹ * _
    have h := mul_le_mul_of_nonneg_left hlower (inv_nonneg.mpr hvolume.le)
    have hcancel : (volume.real (ball center radius))⁻¹ *
        (sourceBound ^ (6 / 5 : ℝ) * volume.real (ball center radius)) = sourceBound ^ (6 / 5 : ℝ) := by
      field_simp [hvolume.ne']
    rwa [hcancel] at h
  have hpower := Real.rpow_le_rpow (Real.rpow_nonneg hsource _) hmean (by norm_num : (0 : ℝ) ≤ 5 / 3)
  have hidentity : (sourceBound ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) = sourceBound ^ 2 := by
    rw [← Real.rpow_mul hsource]
    norm_num
  rwa [hidentity] at hpower

theorem exists_cordes_power_reverse_holder_constant
    (matrixBound defect : ℝ) (hmatrix : 0 ≤ matrixBound)
    (hdefect : 0 ≤ defect) (hdefectSmall : defect < 1) :
    ∃ constant > (0 : ℝ),
      ∀ (coefficient : TensorField) (function source : SpatialPoint → ℝ)
        (sourceBound : ℝ), 0 ≤ sourceBound →
      ContDiff ℝ (⊤ : ℕ∞) function →
      (∀ row column, AEStronglyMeasurable (fun point => coefficient point row column) volume) →
      ∀ (center : SpatialPoint) {radius : ℝ}, 0 < radius →
      ContinuousOn source (closedBall center (2 * radius)) →
      (∀ point ∈ closedBall center (2 * radius), |source point| ≤ sourceBound) →
      (∀ point ∈ closedBall center (2 * radius),
        (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          (coefficient point row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2) →
      (∀ point ∈ closedBall center (2 * radius), ∀ row column,
        |coefficient point row column| ≤ matrixBound) →
      (∀ point ∈ closedBall center (2 * radius), principalValue coefficient function point = source point) →
      (∫ point in ball center radius,
        ((‖frobeniusHessian function point‖ + sourceBound) ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ)) ≤
        constant * volume.real (ball center radius) *
          (⨍ point in ball center (4 * radius),
            (‖frobeniusHessian function point‖ + sourceBound) ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) := by
  obtain ⟨energyConstant, henergyConstant, henergy⟩ :=
    exists_local_cordes_reverse_holder_constant matrixBound hmatrix
  let gap := (1 - defect) ^ 2
  let volumeUnit := volume.real (ball (0 : SpatialPoint) 1)
  let constant := (16 * energyConstant / gap + 2) +
    2048 * energyConstant / gap * volumeUnit ^ (2 / 3 : ℝ)
  have hgapRoot : 0 < 1 - defect := sub_pos.mpr hdefectSmall
  have hgap : 0 < gap := by dsimp only [gap]; positivity
  have hvolumeUnit : 0 < volumeUnit :=
    ENNReal.toReal_pos (measure_ball_pos (μ := volume) _ (by norm_num)).ne' measure_ball_lt_top.ne
  refine ⟨constant, by dsimp only [constant]; positivity, ?_⟩
  intro coefficient function source sourceBound hsourceBound hfunction hcoefficient center radius hradius
    hsource hsourceEstimate hclose hentries hequation
  let magnitude := fun point => ‖frobeniusHessian function point‖
  let powered := fun point => (magnitude point + sourceBound) ^ (6 / 5 : ℝ)
  let averagePower := ⨍ point in ball center (4 * radius), powered point
  have hmagnitude : Continuous magnitude :=
    (continuousOn_univ.mp (continuousOn_frobeniusHessian function univ
      (fun _ _ => hfunction.contDiffAt))).norm
  have hpowered : Continuous powered :=
    (hmagnitude.add continuous_const).rpow_const (fun _ => Or.inr (by norm_num))
  have haveragePower : 0 ≤ averagePower := average_nonneg fun point =>
    Real.rpow_nonneg (add_nonneg (norm_nonneg _) hsourceBound) _
  have hboundByMean : sourceBound ^ 2 ≤ averagePower ^ (5 / 3 : ℝ) :=
    shifted_power_lower_bound magnitude hmagnitude (fun _ => norm_nonneg _) sourceBound hsourceBound
      center (by positivity)
  have hsourceIntegral : (∫ point in ball center (2 * radius), source point ^ 2) ≤
      sourceBound ^ 2 * volume.real (ball center (2 * radius)) := by
    calc
      _ ≤ ∫ _ in ball center (2 * radius), sourceBound ^ 2 :=
        setIntegral_mono_on ((hsource.pow 2).integrableOn_of_subset_isCompact
          (isCompact_closedBall _ _) measurableSet_ball ball_subset_closedBall measure_ball_lt_top.ne)
          (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball
          (fun point hpoint => by
            change source point ^ 2 ≤ sourceBound ^ 2
            simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hsourceBound).mpr
              (hsourceEstimate point (ball_subset_closedBall hpoint)))
      _ = _ := by rw [setIntegral_const]; simp only [smul_eq_mul, mul_comm]
  have hpowerIntegral : (∫ point in ball center (4 * radius), magnitude point ^ (6 / 5 : ℝ)) ≤
      volume.real (ball center (4 * radius)) * averagePower := by
    calc
      _ ≤ ∫ point in ball center (4 * radius), powered point :=
        setIntegral_mono_on (integrableOn_ball_of_continuous
          (hmagnitude.rpow_const (fun _ => Or.inr (by norm_num))) _ _)
          (integrableOn_ball_of_continuous hpowered _ _) measurableSet_ball
          (fun point _ => Real.rpow_le_rpow (norm_nonneg _) (le_add_of_nonneg_right hsourceBound) (by norm_num))
      _ = _ := by
        simpa only [averagePower, smul_eq_mul] using
          (measure_smul_setAverage (μ := volume) powered (s := ball center (4 * radius)) measure_ball_lt_top.ne).symm
  have hnormPower : lpNorm (frobeniusHessian function) (6 / 5)
      (volume.restrict (ball center (4 * radius))) ^ 2 ≤
      (volume.real (ball center (4 * radius)) * averagePower) ^ (5 / 3 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (ENNReal.div_ne_top (by norm_num) (by norm_num))
      (continuousOn_univ.mp (continuousOn_frobeniusHessian function univ
        (fun _ _ => hfunction.contDiffAt))).aestronglyMeasurable]
    norm_num only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
    rw [← Real.rpow_mul_natCast (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _ 2]
    norm_num only
    exact Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
      hpowerIntegral (by norm_num)
  have henergyBound := henergy coefficient function source center radius defect hradius hdefect hdefectSmall
    hfunction hcoefficient hsource hclose hentries hequation
  have henergyFinal : (∫ point in ball center radius, hessianSquare function point) ≤
      energyConstant / gap * (sourceBound ^ 2 * volume.real (ball center (2 * radius)) +
        (radius ^ 2)⁻¹ * (volume.real (ball center (4 * radius)) * averagePower) ^ (5 / 3 : ℝ)) := by
    have h := henergyBound.trans (mul_le_mul_of_nonneg_left
      (add_le_add hsourceIntegral (mul_le_mul_of_nonneg_left hnormPower (by positivity))) henergyConstant.le)
    have hdivided : (∫ point in ball center radius, hessianSquare function point) ≤
        (energyConstant * (sourceBound ^ 2 * volume.real (ball center (2 * radius)) +
          (radius ^ 2)⁻¹ * (volume.real (ball center (4 * radius)) * averagePower) ^ (5 / 3 : ℝ))) / gap :=
      (le_div_iff₀ hgap).mpr (by simpa only [gap, mul_comm] using h)
    exact hdivided.trans_eq (by ring)
  have hsquare : (∫ point in ball center radius, (magnitude point + sourceBound) ^ 2) ≤
      2 * (∫ point in ball center radius, hessianSquare function point) +
        2 * sourceBound ^ 2 * volume.real (ball center radius) := by
    calc
      _ ≤ ∫ point in ball center radius, (2 * magnitude point ^ 2 + 2 * sourceBound ^ 2) :=
        setIntegral_mono_on (integrableOn_ball_of_continuous ((hmagnitude.add continuous_const).pow 2) _ _)
          (integrableOn_ball_of_continuous
            ((continuous_const.mul (hmagnitude.pow 2)).add continuous_const) _ _)
          measurableSet_ball (fun point _ => by
            change (magnitude point + sourceBound)^2 ≤ 2 * magnitude point ^ 2 + 2 * sourceBound ^ 2
            nlinarith only [sq_nonneg (magnitude point - sourceBound)])
      _ = _ := by
        rw [integral_add (μ := volume.restrict (ball center radius))
          (f := fun x => 2 * magnitude x ^ 2) (g := fun _ => 2 * sourceBound ^ 2)
          (show IntegrableOn (fun x => 2 * magnitude x ^ 2) (ball center radius) volume from
            (integrableOn_ball_of_continuous (continuous_const.mul (hmagnitude.pow 2)) _ _))
          (show IntegrableOn (fun _ : SpatialPoint => 2 * sourceBound ^ 2) (ball center radius) volume from
            integrableOn_const measure_ball_lt_top.ne), integral_const_mul, setIntegral_const]
        simp only [magnitude, norm_frobeniusHessian_sq, smul_eq_mul]
        ring
  have hgeometric : (volume.real (ball center (4 * radius))) ^ (5 / 3 : ℝ) =
      1024 * radius ^ 5 * volumeUnit ^ (5 / 3 : ℝ) := by
    have hvolumeFour : volume.real (ball center (4 * radius)) = (4 * radius) ^ 3 * volumeUnit := by
      rw [volume_ball_scaled center hradius 4 (by norm_num)]
      dsimp only [volumeUnit]
      ring
    rw [hvolumeFour, Real.mul_rpow (by positivity) hvolumeUnit.le,
      ← Real.rpow_natCast_mul (by positivity : 0 ≤ 4 * radius) 3 (5 / 3)]
    norm_num only [Nat.cast_ofNat]
    norm_num [mul_pow]
  have hvolume := volume_ball_scaled center hradius 1 (by norm_num)
  have hvolumeTwo := volume_ball_scaled center hradius 2 (by norm_num)
  simp only [one_mul, one_pow] at hvolume
  have hnormalized : energyConstant / gap * (sourceBound ^ 2 * volume.real (ball center (2 * radius)) +
        (radius ^ 2)⁻¹ * (volume.real (ball center (4 * radius)) * averagePower) ^ (5 / 3 : ℝ)) ≤
      (8 * energyConstant / gap + 1024 * energyConstant / gap * volumeUnit ^ (2 / 3 : ℝ)) *
        volume.real (ball center radius) * averagePower ^ (5 / 3 : ℝ) := by
    have hunitPower : volumeUnit ^ (5 / 3 : ℝ) = volumeUnit ^ (2 / 3 : ℝ) * volumeUnit := by
      calc
        _ = volumeUnit ^ ((2 / 3 : ℝ) + 1) := by congr 1; norm_num
        _ = _ := by rw [Real.rpow_add hvolumeUnit, Real.rpow_one]
    have hsourceTerm : energyConstant / gap *
        (sourceBound ^ 2 * volume.real (ball center (2 * radius))) ≤
        (8 * energyConstant / gap) * volume.real (ball center radius) * averagePower ^ (5 / 3 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hboundByMean
        (show 0 ≤ (8 * energyConstant / gap) * volume.real (ball center radius) by positivity)
      rw [hvolumeTwo, hvolume]
      rw [hvolume] at h
      norm_num only at h ⊢
      convert h using 1 <;> ring
    have hHessianTerm : energyConstant / gap * ((radius ^ 2)⁻¹ *
        (volume.real (ball center (4 * radius)) * averagePower) ^ (5 / 3 : ℝ)) =
        (1024 * energyConstant / gap * volumeUnit ^ (2 / 3 : ℝ)) *
          volume.real (ball center radius) * averagePower ^ (5 / 3 : ℝ) := by
      rw [Real.mul_rpow (by positivity) haveragePower, hgeometric, hunitPower, hvolume]
      dsimp only [volumeUnit]
      field_simp [hradius.ne', hgap.ne']
      <;> ring
    calc
      _ = energyConstant / gap * (sourceBound ^ 2 * volume.real (ball center (2 * radius))) +
          energyConstant / gap * ((radius ^ 2)⁻¹ *
            (volume.real (ball center (4 * radius)) * averagePower) ^ (5 / 3 : ℝ)) := by ring
      _ ≤ (8 * energyConstant / gap) * volume.real (ball center radius) * averagePower ^ (5 / 3 : ℝ) +
          (1024 * energyConstant / gap * volumeUnit ^ (2 / 3 : ℝ)) *
            volume.real (ball center radius) * averagePower ^ (5 / 3 : ℝ) :=
        add_le_add hsourceTerm hHessianTerm.le
      _ = _ := by ring
  have hconstantTerm : 2 * sourceBound ^ 2 * volume.real (ball center radius) ≤
      2 * volume.real (ball center radius) * averagePower ^ (5 / 3 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hboundByMean
      (show 0 ≤ 2 * volume.real (ball center radius) by positivity)
    convert h using 1 <;> ring
  have hfinal := hsquare.trans (add_le_add
    (mul_le_mul_of_nonneg_left (henergyFinal.trans hnormalized) (by norm_num : (0 : ℝ) ≤ 2))
    hconstantTerm)
  have hidentity : (fun point => powered point ^ (5 / 3 : ℝ)) =
      fun point => (magnitude point + sourceBound) ^ 2 := by
    funext point
    dsimp only [powered, magnitude]
    rw [← Real.rpow_mul (add_nonneg (norm_nonneg _) hsourceBound)]
    norm_num
  change (∫ point in ball center radius, powered point ^ (5 / 3 : ℝ)) ≤
    constant * volume.real (ball center radius) * averagePower ^ (5 / 3 : ℝ)
  rw [hidentity]
  exact hfinal.trans_eq (by dsimp only [constant]; ring)

end JSPPenrose.CompactFlatHessian
