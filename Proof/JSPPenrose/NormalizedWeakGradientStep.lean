module

public import JSPPenrose.WeakGradientExcessStep
public import JSPPenrose.WeakCampanatoNormalization

/-!
The actual weak-gradient excess step divided by its inner-ball volume.
The RMS quantities belong to the original L2 weak gradient. Mean
minimality and its exact energy decomposition supply the normalization.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity
open Campanato NonlinearEvans

private theorem weak_step_ball_volume (center : SpatialPoint) {radius : ℝ}
    (hradius : 0 < radius) :
    volume.real (ball center radius) = radius ^ 3 * (Real.pi * 4 / 3) := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hradius.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]

theorem exists_normalized_weak_gradient_excess_step
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ constant ≥ (0 : ℝ), ∀ (matrix : CovariantTensor),
      (∀ row column, |matrix row column| ≤ matrixBound) →
      (∀ row column, |matrix row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        inner ℝ (Elliptic.matrixCLM matrix vector) vector) →
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      (Elliptic.matrixCLM matrix : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric →
      ∀ (center : SpatialPoint) {radius : ℝ}, 0 < radius →
      ∀ (graph : H1amb (ball center radius)), graph ∈ W12 (ball center radius) →
      ∀ (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
      (flux forcing : Lp SpatialPoint 2 (volume.restrict (ball center radius))),
      (flux =ᵐ[volume.restrict (ball center radius)] fun point =>
        coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point) →
      (∀ test : H01 (ball center radius),
        inner ℝ flux (vectorOfClasses (fun index => (test : H1amb (ball center radius)) index.succ)) = 0) →
      ∀ coefficientHolder forcingHolder exponent : ℝ,
      0 ≤ coefficientHolder → 0 ≤ forcingHolder →
      (∀ᵐ point ∂volume.restrict (ball center radius),
        ‖Elliptic.matrixCLM matrix - coefficient point‖ ≤ coefficientHolder * radius ^ exponent) →
      ∀ forcingCenter : SpatialPoint,
      (∀ᵐ point ∂volume.restrict (ball center radius),
        ‖forcing point - forcingCenter‖ ≤ forcingHolder * radius ^ exponent) →
      ∀ {ratio : ℝ}, 0 < ratio → ratio < 1 / 2 →
      let gradient := vectorOfClasses (fun index => graph index.succ)
      let outer := volume.restrict (ball center radius)
      let innerMeasure := volume.restrict (ball center (radius * (ratio / 2048)))
      let factor := constant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio)
      rmsDeviation innerMeasure gradient ^ 2 ≤
        (4 * factor / (ratio / 2048) ^ 3) * rmsDeviation outer gradient ^ 2 +
        (2 * ellipticity⁻¹ ^ 2 * (4 * factor + 2) / (ratio / 2048) ^ 3) *
          radius ^ (2 * exponent) *
            (coefficientHolder ^ 2 *
              (rmsDeviation outer gradient ^ 2 + ‖average outer gradient‖ ^ 2) + forcingHolder ^ 2) := by
  obtain ⟨constant, hconstant, hstep⟩ :=
    exists_weak_gradient_excess_step ellipticity matrixBound hellipticity hmatrixBound
  refine ⟨constant, hconstant, ?_⟩
  intro matrix hentries hclose hcoercive hoperator hsymmetric center radius hradius graph hgraph
    coefficient flux forcing hflux hweak coefficientHolder forcingHolder exponent
    hcoefficientHolder hforcingHolder hcoefficient forcingCenter hforcing ratio hratio hratioSmall
  let gradient := vectorOfClasses (fun index => graph index.succ)
  let outer := volume.restrict (ball center radius)
  let scale := ratio / 2048
  let innerMeasure := volume.restrict (ball center (radius * scale))
  let factor := constant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio)
  have hscale : 0 < scale := div_pos hratio (by norm_num)
  have hscaleSmall : scale < 1 := by dsimp only [scale]; linarith
  have hinnerRadius : 0 < radius * scale := mul_pos hradius hscale
  have hsubset : ball center (radius * scale) ⊆ ball center radius :=
    ball_subset_ball (by nlinarith)
  letI : IsFiniteMeasure outer := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  letI : IsFiniteMeasure innerMeasure := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have houterVolume : 0 < outer.real univ := by
    change 0 < (volume.restrict (ball center radius)).real univ
    rw [measureReal_restrict_apply_univ, weak_step_ball_volume center hradius]
    positivity
  have hinnerVolume : 0 < innerMeasure.real univ := by
    change 0 < (volume.restrict (ball center (radius * scale))).real univ
    rw [measureReal_restrict_apply_univ, weak_step_ball_volume center hinnerRadius]
    positivity
  have hvolumeRatio : innerMeasure.real univ = scale ^ 3 * outer.real univ := by
    dsimp only [innerMeasure, outer]
    simp only [measureReal_restrict_apply_univ]
    rw [weak_step_ball_volume center hinnerRadius, weak_step_ball_volume center hradius]
    ring
  have hmem : MemLp gradient 2 outer := Lp.memLp gradient
  have hmemInner : MemLp gradient 2 innerMeasure :=
    hmem.mono_measure (Measure.restrict_mono hsubset le_rfl)
  obtain ⟨improved, hraw⟩ := hstep matrix hentries hclose hcoercive hoperator hsymmetric center hradius
    graph hgraph coefficient flux forcing hflux hweak
    (coefficientHolder * radius ^ exponent) (forcingHolder * radius ^ exponent)
    (mul_nonneg hcoefficientHolder (Real.rpow_nonneg hradius.le exponent))
    (mul_nonneg hforcingHolder (Real.rpow_nonneg hradius.le exponent))
    hcoefficient forcingCenter hforcing (average outer gradient) hratio hratioSmall
  have hradiusScale : radius * ratio / 2048 = radius * scale := by dsimp only [scale]; ring
  rw [hradiusScale] at hraw
  have hminimal := mean_minimizes_deviation_energy innerMeasure gradient hmemInner improved
  have hbound := hminimal.trans hraw
  have hnorm : ‖gradient‖ ^ 2 = ∫ point, ‖gradient point‖ ^ 2 ∂outer := by
    calc
      _ = inner ℝ gradient gradient := (real_inner_self_eq_norm_sq gradient).symm
      _ = ∫ point, inner ℝ (gradient point) (gradient point) ∂outer := L2.inner_def gradient gradient
      _ = _ := integral_congr_ae (Eventually.of_forall fun point => real_inner_self_eq_norm_sq (gradient point))
  have henergy : ‖gradient‖ ^ 2 =
      (rmsDeviation outer gradient ^ 2 + ‖average outer gradient‖ ^ 2) * outer.real univ := by
    have h := normalized_energy_decomposition outer gradient hmem houterVolume
    rw [← hnorm] at h
    exact (div_eq_iff houterVolume.ne').mp h
  have houterExcess := rmsDeviation_square_mul_measure outer gradient houterVolume
  have hinnerExcess := rmsDeviation_square_mul_measure innerMeasure gradient hinnerVolume
  rw [← hinnerExcess, ← houterExcess, henergy] at hbound
  have houterMeasure : volume.real (ball center radius) = outer.real univ :=
    (measureReal_restrict_apply_univ (ball center radius)).symm
  rw [houterMeasure] at hbound
  have hpower : radius ^ (2 * exponent) = (radius ^ exponent) ^ 2 := by
    rw [mul_comm (2 : ℝ) exponent]
    exact Real.rpow_mul_natCast hradius.le exponent 2
  have hnormalization :
      4 * factor * (rmsDeviation outer gradient ^ 2 * outer.real univ) +
        (4 * factor + 2) * (2 * ellipticity⁻¹ ^ 2 *
          ((coefficientHolder * radius ^ exponent) ^ 2 *
              ((rmsDeviation outer gradient ^ 2 + ‖average outer gradient‖ ^ 2) * outer.real univ) +
            (forcingHolder * radius ^ exponent) ^ 2 * outer.real univ)) =
      ((4 * factor / scale ^ 3) * rmsDeviation outer gradient ^ 2 +
        (2 * ellipticity⁻¹ ^ 2 * (4 * factor + 2) / scale ^ 3) * radius ^ (2 * exponent) *
          (coefficientHolder ^ 2 *
            (rmsDeviation outer gradient ^ 2 + ‖average outer gradient‖ ^ 2) + forcingHolder ^ 2)) *
        innerMeasure.real univ := by
    rw [hvolumeRatio, hpower]
    field_simp [hscale.ne'] <;> ring
  change rmsDeviation innerMeasure gradient ^ 2 ≤ _
  apply (mul_le_mul_iff_left₀ hinnerVolume).mp
  exact hbound.trans_eq hnormalization

end

end JSPPenrose.CompactFlatHessian
