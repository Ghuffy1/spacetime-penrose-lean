module

public import JSPPenrose.AffineBallIntegrals
public import EllipticPdes.Embedding.Morrey

/-! A mean-subtracted Poincare bound from the actual segment potential and Young inequality. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Convolution Topology
open EllipticPdes.Embedding

private def meanPoincareKernel (point : SpatialPoint) : ℝ :=
  (ball (0 : SpatialPoint) 2).indicator (fun point => (dist (0 : SpatialPoint) point ^ 2)⁻¹) point

private theorem meanPoincareKernel_nonnegative (point : SpatialPoint) :
    0 ≤ meanPoincareKernel point := by
  exact indicator_nonneg (fun _ _ => by positivity) point

private theorem meanPoincareKernel_integrable : Integrable meanPoincareKernel volume := by
  have hkernel := memLp_inv_dist_pow_ball (E := SpatialPoint) (μ := volume)
    (d := 3) finrank_euclideanSpace_fin (by norm_num) (0 : SpatialPoint)
    (R := 2) (q := 1) (by norm_num) (by norm_num)
  have hintegrable : IntegrableOn (fun point : SpatialPoint =>
      (dist (0 : SpatialPoint) point ^ 2)⁻¹) (ball (0 : SpatialPoint) 2) volume := by
    apply memLp_one_iff_integrable.mp
    simpa only [ENNReal.ofReal_one] using hkernel
  exact hintegrable.integrable_indicator measurableSet_ball

private theorem meanPoincareKernel_mass_positive :
    0 < ∫ point, meanPoincareKernel point := by
  have hsupport : Function.support meanPoincareKernel = ball (0 : SpatialPoint) 2 \ {0} := by
    ext point
    by_cases hball : point ∈ ball (0 : SpatialPoint) 2
    · simp only [meanPoincareKernel, indicator_of_mem hball, Function.mem_support,
        ne_eq, inv_eq_zero, pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0), dist_eq_zero, Set.mem_sdiff,
        mem_singleton_iff, hball, true_and]
      exact ne_comm
    · simp [meanPoincareKernel, indicator_of_notMem hball, Function.mem_support, hball]
  apply (integral_pos_iff_support_of_nonneg meanPoincareKernel_nonnegative
    meanPoincareKernel_integrable).mpr
  rw [hsupport, measure_sdiff_null (measure_singleton (0 : SpatialPoint))]
  exact measure_ball_pos volume (0 : SpatialPoint) (by norm_num)

private theorem meanPoincareKernel_convolution
    (function : SpatialPoint → ℝ) (point : SpatialPoint)
    (hpoint : point ∈ ball (0 : SpatialPoint) 1) :
    (((ball (0 : SpatialPoint) 1).indicator (fun other => ‖fderiv ℝ function other‖))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] meanPoincareKernel) point =
      ∫ other in ball (0 : SpatialPoint) 1,
        ‖fderiv ℝ function other‖ / dist point other ^ 2 := by
  rw [convolution_def]
  conv_rhs => rw [← integral_indicator (μ := volume) measurableSet_ball]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro other
  by_cases hother : other ∈ ball (0 : SpatialPoint) 1
  · have hdistance : dist point other < 2 := by
      calc
        dist point other ≤ dist point 0 + dist 0 other := dist_triangle _ _ _
        _ < 1 + 1 := add_lt_add (mem_ball.mp hpoint)
          (by simpa only [dist_comm] using (mem_ball.mp hother))
        _ = 2 := by norm_num
    have hkernel : point - other ∈ ball (0 : SpatialPoint) 2 := by
      simpa only [mem_ball, dist_zero_right, ← dist_eq_norm] using hdistance
    have hdist : dist (0 : SpatialPoint) (point - other) = dist point other := by
      rw [dist_zero_left, dist_eq_norm]
    simp only [indicator_of_mem hother, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      meanPoincareKernel, indicator_of_mem hkernel, hdist, div_eq_mul_inv]
  · simp only [indicator_of_notMem hother, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul, zero_mul]

theorem exists_mean_poincare_unitBall_constant :
    ∃ constant > (0 : ℝ), ∀ (function : SpatialPoint → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) function → ∀ (exponent : ℝ≥0∞),
      1 ≤ exponent → exponent ≠ ∞ →
      eLpNorm (fun point => function point -
        ⨍ other in ball (0 : SpatialPoint) 1, function other) exponent
          (volume.restrict (ball (0 : SpatialPoint) 1)) ≤
        ENNReal.ofReal constant * eLpNorm (fderiv ℝ function) exponent
          (volume.restrict (ball (0 : SpatialPoint) 1)) := by
  let mass : ℝ := ∫ point, meanPoincareKernel point
  have hmass : 0 < mass := meanPoincareKernel_mass_positive
  have hvolume : 0 < volume.real (ball (0 : SpatialPoint) 1) := by
    exact ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne'
      measure_ball_lt_top.ne
  let factor : ℝ := 2 ^ 3 / (3 * volume.real (ball (0 : SpatialPoint) 1))
  have hfactor : 0 < factor := by dsimp only [factor]; positivity
  refine ⟨factor * mass, mul_pos hfactor hmass, ?_⟩
  intro function hfunction exponent hexponent hfinite
  let gradientSize : SpatialPoint → ℝ :=
    (ball (0 : SpatialPoint) 1).indicator (fun point => ‖fderiv ℝ function point‖)
  let kernel : SpatialPoint → ℝ := mass⁻¹ • meanPoincareKernel
  have hkernelNonnegative : 0 ≤ kernel := by
    intro point
    exact mul_nonneg (inv_nonneg.mpr hmass.le) (meanPoincareKernel_nonnegative point)
  have hkernelMeasurable : AEStronglyMeasurable kernel volume :=
    meanPoincareKernel_integrable.aestronglyMeasurable.const_smul mass⁻¹
  have hkernelIntegral : ∫ point, kernel point = 1 := by
    change (∫ point, mass⁻¹ * meanPoincareKernel point) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hmass.ne'
  have hgradientMeasurable : AEStronglyMeasurable gradientSize volume :=
    ((hfunction.continuous_fderiv (by simp)).norm.aestronglyMeasurable).indicator measurableSet_ball
  have hkernelIdentity : meanPoincareKernel = mass • kernel := by
    funext point
    change meanPoincareKernel point = mass * (mass⁻¹ * meanPoincareKernel point)
    rw [← mul_assoc, mul_inv_cancel₀ hmass.ne', one_mul]
  have hconvolution :
      eLpNorm (gradientSize ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] meanPoincareKernel)
        exponent volume ≤ ENNReal.ofReal mass * eLpNorm gradientSize exponent volume := by
    rw [hkernelIdentity, convolution_smul, eLpNorm_const_smul]
    have hyoung := eLpNorm_convolution_le_of_integral_eq_one hexponent hfinite
      hkernelNonnegative hkernelMeasurable hkernelIntegral hgradientMeasurable
    rw [← convolution_lsmul_comm gradientSize kernel] at hyoung
    simpa only [Real.enorm_eq_ofReal hmass.le] using
      mul_le_mul_of_nonneg_left hyoung (by positivity)
  have hpointwise (point : SpatialPoint) (hpoint : point ∈ ball (0 : SpatialPoint) 1) :
      ‖function point - ⨍ other in ball (0 : SpatialPoint) 1, function other‖ ≤
        factor * (gradientSize ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          meanPoincareKernel) point := by
    rw [meanPoincareKernel_convolution function point hpoint]
    apply oscillation_le_potential_convex (d := 3) finrank_euclideanSpace_fin hfunction
      (by norm_num) point measurableSet_ball (convex_ball _ _) hpoint
      (measure_ball_pos volume (0 : SpatialPoint) (by norm_num)).ne' measure_ball_lt_top.ne
      (by norm_num : (0 : ℝ) < 2)
    · intro other hother
      change dist other point < 2
      calc
        dist other point ≤ dist other 0 + dist 0 point := dist_triangle _ _ _
        _ < 1 + 1 := add_lt_add (mem_ball.mp hother)
          (by simpa only [dist_comm] using (mem_ball.mp hpoint))
        _ = 2 := by norm_num
    · exact riesz_potential_integrableOn (d := 3) finrank_euclideanSpace_fin hfunction
        (by norm_num) (0 : SpatialPoint) point (by norm_num) hpoint
  have hnorm : eLpNorm (fun point => function point -
        ⨍ other in ball (0 : SpatialPoint) 1, function other) exponent
          (volume.restrict (ball (0 : SpatialPoint) 1)) ≤
      ENNReal.ofReal factor * eLpNorm
        (gradientSize ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] meanPoincareKernel) exponent
          (volume.restrict (ball (0 : SpatialPoint) 1)) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hfunction.continuous.sub continuous_const).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_ball] with point hpoint
    simpa +instances only [Real.norm_eq_abs, Pi.sub_apply] using (hpointwise point hpoint).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) hfactor.le)
  calc
    _ ≤ ENNReal.ofReal factor * eLpNorm
        (gradientSize ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] meanPoincareKernel)
          exponent volume := hnorm.trans (mul_le_mul_of_nonneg_left
            (eLpNorm_mono_measure _ Measure.restrict_le_self) (by positivity))
    _ ≤ ENNReal.ofReal factor * (ENNReal.ofReal mass * eLpNorm gradientSize exponent volume) :=
      mul_le_mul_of_nonneg_left hconvolution (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hfactor.le]
      congr 1
      change eLpNorm ((ball (0 : SpatialPoint) 1).indicator
        (fun point => ‖fderiv ℝ function point‖)) exponent volume = _
      rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
      exact eLpNorm_norm _ (hfunction.continuous_fderiv (by simp)).aestronglyMeasurable

end JSPPenrose
