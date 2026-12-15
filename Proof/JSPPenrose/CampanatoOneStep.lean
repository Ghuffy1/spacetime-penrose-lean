module

public import JSPPenrose.ConstantComparisonConstruction
public import JSPPenrose.HessianExcessComparison
public import JSPPenrose.ScaledHarmonicOscillation

/-!
One excess step for an actual smooth variable-coefficient equation. The
Dirichlet correction is constructed from the equation, and its constant
source comparison supplies a better reference Hessian on a smaller ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

theorem exists_constant_comparison_excess_step
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ harmonicConstant ≥ (0 : ℝ), ∃ correctionConstant ≥ (0 : ℝ),
      ∀ (coefficient : TensorField) (matrix : CovariantTensor) (function source : SpatialPoint → ℝ),
      (∀ row column, |matrix row column| ≤ matrixBound) →
      (∀ row column, |matrix row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        ⟪Elliptic.matrixCLM matrix vector, vector⟫) →
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      (Elliptic.matrixCLM matrix : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) coefficient point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) source point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, principalValue coefficient function point = source point) →
      ∀ coefficientOscillation sourceOscillation : ℝ,
      0 ≤ coefficientOscillation → 0 ≤ sourceOscillation →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ∀ row column,
        |coefficient point row column - matrix row column| ≤ coefficientOscillation) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        |source point - source 0| ≤ sourceOscillation) →
      ∀ (reference : CovariantTensor) {ratio : ℝ}, 0 < ratio → ratio < 1 / 2 →
      ∃ improvedReference : CovariantTensor,
      (∫ point in closedBall (0 : SpatialPoint) (ratio / 4096),
        hessianExcessSquare function improvedReference point) ≤
        4 * harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) *
          (∫ point in closedBall (0 : SpatialPoint) 2, hessianExcessSquare function reference point) +
        (4 * harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) + 2) *
          correctionConstant *
          (2 * sourceOscillation ^ 2 * volume.real (closedBall (0 : SpatialPoint) 2) +
            18 * coefficientOscillation ^ 2 *
              (∫ point in closedBall (0 : SpatialPoint) 2, hessianSquare function point)) := by
  obtain ⟨correctionConstant, hcorrectionConstant, hcomparison⟩ :=
    exists_uniform_constant_comparison ellipticity matrixBound hellipticity hmatrixBound
  obtain ⟨harmonicConstant, hharmonicConstant, hoscillation⟩ :=
    exists_uniform_scaled_harmonic_oscillation ellipticity matrixBound hellipticity hmatrixBound
  refine ⟨harmonicConstant, hharmonicConstant, correctionConstant, hcorrectionConstant, ?_⟩
  intro coefficient matrix function source hentries hclose hcoercive hoperator hsymmetric
    hcoefficient hfunction hsource hequation coefficientOscillation sourceOscillation
    hcoefficientOscillation hsourceOscillation hcoefficientBound hsourceBound reference ratio hratio hratioSmall
  obtain ⟨correction, hcorrection, hdifference, hdifferenceEquation, hcorrectionEnergy⟩ :=
    hcomparison coefficient matrix function source hentries hclose hcoercive hsymmetric
      hcoefficient hfunction hsource hequation coefficientOscillation sourceOscillation
      hcoefficientOscillation hsourceOscillation hcoefficientBound hsourceBound
  let difference : SpatialPoint → ℝ := fun point => function point - correction point
  let improvedReference : CovariantTensor := fun row column =>
    partialD row (partialD column difference) 0
  let comparisonBall := closedBall (0 : SpatialPoint) (1 / 2048)
  let innerBall := closedBall (0 : SpatialPoint) (ratio / 4096)
  have hcomparisonSmall : comparisonBall ⊆ ball (0 : SpatialPoint) (1 / 256) :=
    closedBall_subset_ball (by norm_num)
  have hcomparisonOuter : comparisonBall ⊆ closedBall (0 : SpatialPoint) 2 :=
    closedBall_subset_closedBall (by norm_num)
  have hinnerComparison : innerBall ⊆ comparisonBall :=
    closedBall_subset_closedBall (by linarith)
  have hinnerSmall : innerBall ⊆ ball (0 : SpatialPoint) (1 / 256) :=
    hinnerComparison.trans hcomparisonSmall
  have hfunctionComparison (point : SpatialPoint) (hpoint : point ∈ comparisonBall) :
      ContDiffAt ℝ (⊤ : ℕ∞) function point := hfunction point (hcomparisonOuter hpoint)
  have hcorrectionComparison (point : SpatialPoint) (hpoint : point ∈ comparisonBall) :
      ContDiffAt ℝ (⊤ : ℕ∞) correction point :=
    hcorrection.contDiffAt (isOpen_ball.mem_nhds (hcomparisonSmall hpoint))
  have hdifferenceComparison (point : SpatialPoint) (hpoint : point ∈ comparisonBall) :
      ContDiffAt ℝ (⊤ : ℕ∞) difference point :=
    hdifference.contDiffAt (isOpen_ball.mem_nhds (hcomparisonSmall hpoint))
  have hosc := hoscillation matrix difference (source 0) 0
    (scale := 1 / 4096) (by norm_num) hcoercive hoperator hentries hclose
    (by
      intro point hpoint
      apply hdifferenceComparison point
      simpa only [comparisonBall, show (1 / 4096 : ℝ) * 2 = 1 / 2048 by norm_num] using hpoint)
    (by
      intro point hpoint
      apply hdifferenceEquation point
      apply hcomparisonSmall
      simpa only [comparisonBall, show (1 / 4096 : ℝ) * 2 = 1 / 2048 by norm_num] using hpoint)
    reference hratio.le hratioSmall
  have hosc' : (∫ point in innerBall, hessianExcessSquare difference improvedReference point) ≤
      harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) *
        (∫ point in comparisonBall, hessianExcessSquare difference reference point) := by
    simpa only [innerBall, comparisonBall, improvedReference,
      show (1 / 4096 : ℝ) * ratio = ratio / 4096 by ring,
      show (1 / 4096 : ℝ) * 2 = 1 / 2048 by norm_num] using hosc
  have hdifferenceEnergy := integral_hessianExcessSquare_sub_le function correction reference
    comparisonBall (isCompact_closedBall _ _) isClosed_closedBall.measurableSet
    hfunctionComparison hcorrectionComparison
  have horiginalExcess : (∫ point in comparisonBall, hessianExcessSquare function reference point) ≤
      ∫ point in closedBall (0 : SpatialPoint) 2, hessianExcessSquare function reference point :=
    setIntegral_mono_set
      ((hessianExcessSquare_continuousOn_of_smooth function reference _ hfunction).integrableOn_compact
        (isCompact_closedBall _ _))
      (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Eventually.of_forall fun point hpoint => hcomparisonOuter hpoint)
  have hcorrectionRestriction : (∫ point in innerBall, hessianSquare correction point) ≤
      ∫ point in comparisonBall, hessianSquare correction point :=
    setIntegral_mono_set
      ((hessianSquare_continuousOn_of_smooth correction comparisonBall hcorrectionComparison).integrableOn_compact
        (isCompact_closedBall _ _))
      (Eventually.of_forall fun _ => hessianSquare_nonnegative _ _)
      (Eventually.of_forall fun point hpoint => hinnerComparison hpoint)
  have hreturn := integral_hessianExcessSquare_le_sub function correction improvedReference
    innerBall (isCompact_closedBall _ _) isClosed_closedBall.measurableSet
    (fun point hpoint => hfunctionComparison point (hinnerComparison hpoint))
    (fun point hpoint => hcorrectionComparison point (hinnerComparison hpoint))
  have hfactor : 0 ≤ harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) := by
    positivity
  have hcomparisonBound : (∫ point in comparisonBall, hessianExcessSquare difference reference point) ≤
      2 * (∫ point in closedBall (0 : SpatialPoint) 2, hessianExcessSquare function reference point) +
        2 * (∫ point in comparisonBall, hessianSquare correction point) := by
    exact hdifferenceEnergy.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left horiginalExcess (by norm_num : (0 : ℝ) ≤ 2)) _)
  have hscaled := mul_le_mul_of_nonneg_left hcomparisonBound hfactor
  have hreturnBound := add_le_add
    (mul_le_mul_of_nonneg_left (hosc'.trans hscaled) (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hcorrectionRestriction (by norm_num : (0 : ℝ) ≤ 2))
  have hcorrectionFactor : 0 ≤ 4 * harmonicConstant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) + 2 := by
    positivity
  change (∫ point in comparisonBall, hessianSquare correction point) ≤ _ at hcorrectionEnergy
  have hcorrectionScaled := mul_le_mul_of_nonneg_left hcorrectionEnergy hcorrectionFactor
  refine ⟨improvedReference, ?_⟩
  change (∫ point in innerBall, hessianExcessSquare function improvedReference point) ≤ _
  nlinarith only [hreturn.trans hreturnBound, hcorrectionScaled]

end

end JSPPenrose.CompactFlatHessian
