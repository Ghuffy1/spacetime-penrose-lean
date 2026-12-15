module
public import JSPPenrose.CenteredFrozenComparison

public import JSPPenrose.ScalarHarmonicReplacement
public import PoissonPorts.ConstantHarmonicGraph
public import JSPPenrose.ConstantDirichletClassical
public import PoissonPorts.ScaledGradientOscillation
public import PoissonPorts.WeakComparisonExcess

/-! The actual energy of a homogeneous H01 correction controls the gradient excess. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity
open NonlinearEvans

theorem exists_harmonic_correction_excess_step
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ constant ≥ (0 : ℝ), ∀ (matrix : CovariantTensor),
      ∀ _hentries : (∀ row column, |matrix row column| ≤ matrixBound),
      (∀ row column, |matrix row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      ∀ _hcoercive : (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        inner ℝ (Elliptic.matrixCLM matrix vector) vector),
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      (Elliptic.matrixCLM matrix : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric →
      ∀ (center : SpatialPoint) {radius : ℝ}, 0 < radius →
      ∀ (graph : H1amb (ball center radius)) (correction : H01 (ball center radius)),
      (graph - (correction : H1amb (ball center radius))) ∈ W12 (ball center radius) →
      (∀ test : H01 (ball center radius),
        (∑ row, ∑ column, matrix row column *
          inner ℝ ((graph - (correction : H1amb (ball center radius))) row.succ)
            ((test : H1amb (ball center radius)) column.succ)) = 0) →
      ∀ (reference : SpatialPoint) {ratio : ℝ}, 0 < ratio → ratio < 1 / 2 →
      ∃ improved : SpatialPoint,
        Campanato.deviationEnergy (volume.restrict (ball center (radius * ratio / 2048)))
            (vectorOfClasses (fun index => graph index.succ)) improved ≤
          4 * (constant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio)) *
            Campanato.deviationEnergy (volume.restrict (ball center radius))
              (vectorOfClasses (fun index => graph index.succ)) reference +
          (4 * (constant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio)) + 2) *
            (∑ index : SpatialIndex, ‖(correction : H1amb (ball center radius)) index.succ‖ ^ 2) := by
  obtain ⟨constant, hconstant, hoscillation⟩ :=
    exists_uniform_scaled_gradient_oscillation ellipticity matrixBound hellipticity hmatrixBound
  refine ⟨constant, hconstant, ?_⟩
  intro matrix hentries hclose hcoercive hoperator hsymmetric center radius hradius graph correction
    hharmonic hhomogeneous reference ratio hratio hratioSmall
  let harmonic := graph - (correction : H1amb (ball center radius))
  obtain ⟨representative, hsmooth, hvalue, hgradient, hlocal⟩ :=
    exists_smooth_constant_harmonic_graph_representative matrix ellipticity matrixBound
      hellipticity hmatrixBound hentries hcoercive hsymmetric center hradius harmonic
      hharmonic hhomogeneous
  let originalGradient := vectorOfClasses (fun index => graph index.succ)
  let correctionGradient := vectorOfClasses (fun index => (correction : H1amb (ball center radius)) index.succ)
  let comparisonRegion := closedBall center (radius / 1024)
  let innerRegion := ball center (radius * ratio / 2048)
  let innerClosed := closedBall center (radius * ratio / 2048)
  have hcomparisonSmooth : comparisonRegion ⊆ ball center (radius / 512) :=
    closedBall_subset_ball (by linarith)
  have hcomparisonAE : comparisonRegion ⊆ ball center (radius / 256) :=
    closedBall_subset_ball (by linarith)
  have hcomparisonOuter : comparisonRegion ⊆ ball center radius :=
    closedBall_subset_ball (by linarith)
  have hinnerComparison : innerRegion ⊆ comparisonRegion := by
    apply ball_subset_closedBall.trans
    apply closedBall_subset_closedBall
    nlinarith
  have hinnerClosedComparison : innerClosed ⊆ comparisonRegion := by
    apply closedBall_subset_closedBall
    nlinarith
  have hhalf : ball center (radius / 512) ⊆ ball center (radius / 256) :=
    ball_subset_ball (by linarith only [hradius])
  have hequation : ∀ point ∈ ball center (radius / 512),
      principalValue (fun _ => matrix) representative point = 0 :=
    constant_principal_equation_of_localWeakSol isOpen_ball matrix hsymmetric representative (fun _ => 0)
      (hsmooth.of_le (by simp)) continuousOn_const
      (WeakComparison.localWeakSol_restrict hhalf
        (operator := constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hentries hcoercive)
        hlocal)
  have hosc := hoscillation matrix representative center (scale := radius / 2048) (by positivity)
    hcoercive hoperator hentries hclose
    (by
      intro point hpoint
      apply hsmooth.contDiffAt
      apply isOpen_ball.mem_nhds
      apply hcomparisonSmooth
      simpa only [comparisonRegion, show radius / 2048 * 2 = radius / 1024 by ring] using hpoint)
    (by
      intro point hpoint
      apply hequation point
      apply hcomparisonSmooth
      simpa only [comparisonRegion, show radius / 2048 * 2 = radius / 1024 by ring] using hpoint)
    reference hratio.le hratioSmall
  have hosc' : Campanato.deviationEnergy (volume.restrict innerClosed) (gradient representative)
      (gradient representative center) ≤
      (constant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio)) *
        Campanato.deviationEnergy (volume.restrict comparisonRegion) (gradient representative) reference := by
    simpa only [Campanato.deviationEnergy, gradientExcessSquare, innerClosed, comparisonRegion,
      show radius / 2048 * ratio = radius * ratio / 2048 by ring,
      show radius / 2048 * 2 = radius / 1024 by ring] using hosc
  have hdecomposition : originalGradient =ᵐ[volume.restrict comparisonRegion]
      fun point => gradient representative point + correctionGradient point := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hcomparisonOuter
        (vectorOfClasses_ae (fun index => graph index.succ)),
      ae_restrict_of_ae_restrict_of_subset hcomparisonOuter
        (vectorOfClasses_ae (fun index => (correction : H1amb (ball center radius)) index.succ)),
      ae_all_iff.mpr (fun index => ae_restrict_of_ae_restrict_of_subset hcomparisonAE (hgradient index)),
      ae_all_iff.mpr (fun index : SpatialIndex => ae_restrict_of_ae_restrict_of_subset hcomparisonOuter
        (Lp.coeFn_sub (graph index.succ) ((correction : H1amb (ball center radius)) index.succ)))]
      with point horiginal hcorrection hgradientPoint hsub
    ext index
    change vectorOfClasses (fun index => graph index.succ) point index =
      gradient representative point index +
        vectorOfClasses (fun index => (correction : H1amb (ball center radius)) index.succ) point index
    rw [horiginal, hcorrection]
    change graph index.succ point = gradient representative point index +
      (correction : H1amb (ball center radius)) index.succ point
    rw [gradient_coordinate_apply, ← partialD_eq_partialDerivative, hgradientPoint index]
    change graph index.succ point = harmonic index.succ point +
      (correction : H1amb (ball center radius)) index.succ point
    change graph index.succ point =
      (graph index.succ - (correction : H1amb (ball center radius)) index.succ) point + _
    rw [hsub index, Pi.sub_apply]
    abel
  let : IsFiniteMeasure (volume.restrict (ball center radius)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (μ := (volume : Measure SpatialPoint))
      (ball_subset_closedBall (x := center) (ε := radius))).trans_lt (isCompact_closedBall center radius).measure_lt_top⟩
  let : IsFiniteMeasure (volume.restrict comparisonRegion) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall _ _).measure_lt_top⟩
  let : IsFiniteMeasure (volume.restrict innerRegion) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hinnerComparison).trans_lt (isCompact_closedBall _ _).measure_lt_top⟩
  have hharmonicMem : MemLp (gradient representative) 2 (volume.restrict comparisonRegion) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact isClosed_closedBall.measurableSet
      (isCompact_closedBall _ _) Subset.rfl (fun point hpoint =>
        (coordinate_gradient_contDiffAt_one ((hsmooth.contDiffAt
          (isOpen_ball.mem_nhds (hcomparisonSmooth hpoint))).of_le (by simp))).continuousAt.continuousWithinAt) 2
  have hcentered := hharmonicMem.sub (memLp_const (gradient representative center))
  have henergyMem : Integrable (fun point => ‖gradient representative point - gradient representative center‖ ^ 2)
      (volume.restrict comparisonRegion) :=
    (memLp_two_iff_integrable_sq_norm hcentered.aestronglyMeasurable).mp hcentered
  have hinnerEnergy : Campanato.deviationEnergy (volume.restrict innerRegion) (gradient representative)
      (gradient representative center) ≤
      Campanato.deviationEnergy (volume.restrict innerClosed) (gradient representative)
        (gradient representative center) := by
    exact setIntegral_mono_set (IntegrableOn.mono_set henergyMem hinnerClosedComparison)
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ hp => ball_subset_closedBall hp)
  have hfactor : 0 ≤ constant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio) := by positivity
  have htransfer := Campanato.weak_comparison_excess_step volume hinnerComparison hcomparisonOuter
    originalGradient (gradient representative) correctionGradient (Lp.memLp originalGradient)
    (Lp.memLp correctionGradient) hdecomposition reference (gradient representative center)
    (constant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio)) hfactor
    (hinnerEnergy.trans hosc')
  have hcorrectionNorm : (∫ point in ball center radius, ‖correctionGradient point‖ ^ 2) =
      ∑ index : SpatialIndex, ‖(correction : H1amb (ball center radius)) index.succ‖ ^ 2 := by
    have hnormIdentity : (∫ point in ball center radius, ‖correctionGradient point‖ ^ 2) =
        inner ℝ correctionGradient correctionGradient := by
      rw [L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun point =>
        (real_inner_self_eq_norm_sq _).symm)
    rw [hnormIdentity]
    have h := vectorOfClasses_inner
      (fun index => (correction : H1amb (ball center radius)) index.succ)
      (fun index => (correction : H1amb (ball center radius)) index.succ)
    simpa only [correctionGradient, real_inner_self_eq_norm_sq] using h
  rw [hcorrectionNorm] at htransfer
  exact ⟨gradient representative center, htransfer⟩

end

end JSPPenrose.CompactFlatHessian
