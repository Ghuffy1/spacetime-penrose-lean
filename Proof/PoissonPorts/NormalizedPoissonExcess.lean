module

public import PoissonPorts.ScalarPoissonExcess
public import JSPPenrose.WeakCampanatoNormalization
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The scalar-source excess step has a common normalization by the actual ball volume. -/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity
open Campanato NonlinearEvans

private theorem poisson_ball_volume (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius) :
    volume.real (ball center radius) = radius ^ 3 * (Real.pi * 4 / 3) := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hradius.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]

theorem exists_normalized_scalar_poisson_excess_step
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ constant ≥ (0 : ℝ), ∀ (matrix : CovariantTensor),
      ∀ hentries : (∀ row column, |matrix row column| ≤ matrixBound),
      (∀ row column, |matrix row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      ∀ hcoercive : (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        inner ℝ (Elliptic.matrixCLM matrix vector) vector),
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      (Elliptic.matrixCLM matrix : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric →
      ∀ (center : SpatialPoint) {radius : ℝ}, 0 < radius →
      ∀ (graph : H1amb (ball center radius)) (source : L2D (ball center radius)),
      IsLocalWeakSolution
        (constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hentries hcoercive)
        (ball center radius) graph source →
      ∀ {ratio : ℝ}, 0 < ratio → ratio < 1 / 2 →
      let gradient := vectorOfClasses (fun index => graph index.succ)
      let scale := ratio / 2048
      let factor := constant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio)
      rmsDeviation (volume.restrict (ball center (radius * scale))) gradient ^ 2 ≤
        (4 * factor / scale ^ 3) * rmsDeviation (volume.restrict (ball center radius)) gradient ^ 2 +
        ((4 * factor + 2) * ((2 * radius ^ 2 / 3) / ellipticity ^ 2) * ‖source‖ ^ 2) /
          (scale ^ 3 * volume.real (ball center radius)) := by
  obtain ⟨constant, hconstant, hstep⟩ :=
    exists_scalar_poisson_excess_step ellipticity matrixBound hellipticity hmatrixBound
  refine ⟨constant, hconstant, ?_⟩
  intro matrix hentries hclose hcoercive hoperator hsymmetric center radius hradius graph source
    hsolution ratio hratio hratioSmall
  let gradient := vectorOfClasses (fun index => graph index.succ)
  let scale := ratio / 2048
  let factor := constant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio)
  let outer := volume.restrict (ball center radius)
  let innerMeasure := volume.restrict (ball center (radius * scale))
  have hscale : 0 < scale := div_pos hratio (by norm_num)
  have hscaleSmall : scale < 1 := by dsimp only [scale]; linarith
  have hinnerRadius : 0 < radius * scale := mul_pos hradius hscale
  have hsubset : ball center (radius * scale) ⊆ ball center radius :=
    ball_subset_ball (by nlinarith)
  letI : IsFiniteMeasure outer := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  letI : IsFiniteMeasure innerMeasure := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have houterVolume : 0 < outer.real univ := by
    change 0 < (volume.restrict (ball center radius)).real univ
    rw [measureReal_restrict_apply_univ, poisson_ball_volume center hradius]
    positivity
  have hinnerVolume : 0 < innerMeasure.real univ := by
    change 0 < (volume.restrict (ball center (radius * scale))).real univ
    rw [measureReal_restrict_apply_univ, poisson_ball_volume center hinnerRadius]
    positivity
  have hvolumeRatio : innerMeasure.real univ = scale ^ 3 * outer.real univ := by
    dsimp only [innerMeasure, outer]
    simp only [measureReal_restrict_apply_univ]
    rw [poisson_ball_volume center hinnerRadius, poisson_ball_volume center hradius]
    ring
  have hmem : MemLp gradient 2 outer := Lp.memLp gradient
  have hmemInner : MemLp gradient 2 innerMeasure :=
    hmem.mono_measure (Measure.restrict_mono hsubset le_rfl)
  obtain ⟨improved, hraw⟩ := hstep matrix hentries hclose hcoercive hoperator hsymmetric center
    hradius graph source hsolution (average outer gradient) hratio hratioSmall
  have hradiusScale : radius * ratio / 2048 = radius * scale := by dsimp only [scale]; ring
  rw [hradiusScale] at hraw
  have hbound := (mean_minimizes_deviation_energy innerMeasure gradient hmemInner improved).trans hraw
  have houterExcess := rmsDeviation_square_mul_measure outer gradient houterVolume
  have hinnerExcess := rmsDeviation_square_mul_measure innerMeasure gradient hinnerVolume
  rw [← hinnerExcess, ← houterExcess] at hbound
  have hnormalization :
      4 * factor * (rmsDeviation outer gradient ^ 2 * outer.real univ) +
        (4 * factor + 2) * (((2 * radius ^ 2 / 3) / ellipticity ^ 2) * ‖source‖ ^ 2) =
      ((4 * factor / scale ^ 3) * rmsDeviation outer gradient ^ 2 +
        ((4 * factor + 2) * ((2 * radius ^ 2 / 3) / ellipticity ^ 2) * ‖source‖ ^ 2) /
          (scale ^ 3 * outer.real univ)) * innerMeasure.real univ := by
    rw [hvolumeRatio]
    field_simp [hscale.ne', houterVolume.ne'] <;> ring
  have hresult := (mul_le_mul_iff_left₀ hinnerVolume).mp (hbound.trans_eq hnormalization)
  simpa only [outer, innerMeasure, gradient, scale, factor, measureReal_restrict_apply_univ] using hresult

end

end JSPPenrose.CompactFlatHessian
