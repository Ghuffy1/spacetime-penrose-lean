module

public import JSPPenrose.ScaledComparisonStep
public import JSPPenrose.CampanatoNormalization

/-!
The actual comparison step controls the squared root-mean-square Hessian
excess after normalization by ball volume. The total Hessian energy is
replaced by its exact mean-plus-excess decomposition.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

theorem closedBall_real_volume_positive (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius) :
    0 < volume.real (closedBall center radius) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume center hradius).ne'
    (isCompact_closedBall center radius).measure_ne_top

theorem exists_normalized_comparison_excess_step
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ harmonicConstant ≥ (0 : ℝ), ∃ correctionConstant ≥ (0 : ℝ),
      ∀ (coefficient : TensorField) (matrix : CovariantTensor) (function source : SpatialPoint → ℝ)
      (center : SpatialPoint) {scale : ℝ}, 0 < scale →
      (∀ row column, |matrix row column| ≤ matrixBound) →
      (∀ row column, |matrix row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        ⟪Elliptic.matrixCLM matrix vector, vector⟫) →
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      (Elliptic.matrixCLM matrix : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric →
      (∀ point ∈ closedBall center (scale * 2), ContDiffAt ℝ (⊤ : ℕ∞) coefficient point) →
      (∀ point ∈ closedBall center (scale * 2), ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall center (scale * 2), ContDiffAt ℝ (⊤ : ℕ∞) source point) →
      (∀ point ∈ closedBall center (scale * 2), principalValue coefficient function point = source point) →
      ∀ coefficientOscillation sourceOscillation : ℝ,
      0 ≤ coefficientOscillation → 0 ≤ sourceOscillation →
      (∀ point ∈ closedBall center (scale * 2), ∀ row column,
        |coefficient point row column - matrix row column| ≤ coefficientOscillation) →
      (∀ point ∈ closedBall center (scale * 2),
        |source point - source center| ≤ sourceOscillation) →
      ∀ {ratio : ℝ}, 0 < ratio → ratio < 1 / 2 →
      let outer := closedBall center (scale * 2)
      let inner := closedBall center (scale * (ratio / 4096))
      hessianRmsExcess function inner ^ 2 ≤
        (4 * harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio)) *
          (volume.real outer / volume.real inner) * hessianRmsExcess function outer ^ 2 +
        (4 * harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) + 2) *
          correctionConstant * (volume.real outer / volume.real inner) *
          (2 * sourceOscillation ^ 2 + 18 * coefficientOscillation ^ 2 *
            (hessianRmsExcess function outer ^ 2 + ‖hessianMean function outer‖ ^ 2)) := by
  obtain ⟨harmonicConstant, hharmonicConstant, correctionConstant, hcorrectionConstant, hstep⟩ :=
    exists_scaled_comparison_excess_step ellipticity matrixBound hellipticity hmatrixBound
  refine ⟨harmonicConstant, hharmonicConstant, correctionConstant, hcorrectionConstant, ?_⟩
  intro coefficient matrix function source center scale hscale hentries hclose hcoercive hoperator hsymmetric
    hcoefficient hfunction hsource hequation coefficientOscillation sourceOscillation
    hcoefficientOscillation hsourceOscillation hcoefficientBound hsourceBound ratio hratio hratioSmall
  let outer := closedBall center (scale * 2)
  let inner := closedBall center (scale * (ratio / 4096))
  let factor := 4 * harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio)
  have houterVolume : 0 < volume.real outer := closedBall_real_volume_positive center (by positivity)
  have hinnerVolume : 0 < volume.real inner := closedBall_real_volume_positive center (by positivity)
  let : IsFiniteMeasure (volume.restrict outer) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  let : IsFiniteMeasure (volume.restrict inner) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  have hsubset : inner ⊆ outer :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (by linarith) hscale.le)
  have hmemOuter := frobeniusHessian_memLp_of_smooth function outer
    (isCompact_closedBall _ _) isClosed_closedBall.measurableSet hfunction
  have hmemInner := frobeniusHessian_memLp_of_smooth function inner
    (isCompact_closedBall _ _) isClosed_closedBall.measurableSet
    (fun point hpoint => hfunction point (hsubset hpoint))
  obtain ⟨improvedReference, hraw⟩ := hstep coefficient matrix function source center hscale
    hentries hclose hcoercive hoperator hsymmetric hcoefficient hfunction hsource hequation
    coefficientOscillation sourceOscillation hcoefficientOscillation hsourceOscillation
    hcoefficientBound hsourceBound (hessianMeanMatrix function outer) hratio hratioSmall
  have hminimal := hessian_mean_minimizes_excess function inner hmemInner improvedReference
  have hbound := hminimal.trans hraw
  change hessianMeanEnergy function inner ≤
    factor * hessianMeanEnergy function outer + (factor + 2) * correctionConstant *
      (2 * sourceOscillation ^ 2 * volume.real outer +
        18 * coefficientOscillation ^ 2 * (∫ point in outer, hessianSquare function point)) at hbound
  rw [hessianMeanEnergy_eq_rms_mul_volume function inner hinnerVolume,
    hessianMeanEnergy_eq_rms_mul_volume function outer houterVolume,
    hessian_energy_eq_normalized_mul_volume function outer houterVolume hmemOuter] at hbound
  change hessianRmsExcess function inner ^ 2 ≤ _
  apply (mul_le_mul_iff_left₀ hinnerVolume).mp
  have hidentity :
      (factor * (volume.real outer / volume.real inner) * hessianRmsExcess function outer ^ 2 +
        (factor + 2) * correctionConstant * (volume.real outer / volume.real inner) *
          (2 * sourceOscillation ^ 2 + 18 * coefficientOscillation ^ 2 *
            (hessianRmsExcess function outer ^ 2 + ‖hessianMean function outer‖ ^ 2))) * volume.real inner =
      factor * (hessianRmsExcess function outer ^ 2 * volume.real outer) +
        (factor + 2) * correctionConstant *
          (2 * sourceOscillation ^ 2 * volume.real outer +
            18 * coefficientOscillation ^ 2 *
              ((hessianRmsExcess function outer ^ 2 + ‖hessianMean function outer‖ ^ 2) * volume.real outer)) := by
    field_simp [hinnerVolume.ne']
  rw [hidentity]
  exact hbound

end

end JSPPenrose.CompactFlatHessian
