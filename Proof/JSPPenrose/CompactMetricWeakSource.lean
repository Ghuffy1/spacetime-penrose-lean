module

public import JSPPenrose.UnboundedMetricWeakSource
public import JSPPenrose.ScalarSourceGeometry

/-!
Fixed C1 coefficient fields on a compact neighborhood provide all
quantitative inputs to the unbounded-vector weak source chain rule.
The vector itself needs only a genuine H1 weak derivative.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.WeakRegularizedSource

theorem compact_metric_source_hasWeakFDerivOn
    (region compact : Set SpatialPoint) (hregion : IsOpen region)
    (hcompact : IsCompact compact) (hnonempty : compact.Nonempty) (hsubset : region ⊆ compact)
    (coefficient : TensorField) (weight regularizer forcing : SpatialPoint → ℝ)
    (vector : SpatialPoint → SpatialPoint)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hcoefficient : ∀ point ∈ compact, ContDiffAt ℝ 1 coefficient point)
    (hweight : ∀ point ∈ compact, ContDiffAt ℝ 1 weight point)
    (hregularizer : ∀ point ∈ compact, ContDiffAt ℝ 1 regularizer point)
    (hforcing : ∀ point ∈ compact, ContDiffAt ℝ 1 forcing point)
    (hvector : MemLp vector 2 (volume.restrict region))
    (hvectorWeak : ∀ index, EllipticPdes.HasWeakFDerivOn ⟨region, hregion⟩
      (fun point => vector point index) (vectorDerivative index) volume)
    (hvectorDerivative : ∀ index, MemLp (vectorDerivative index) 2 (volume.restrict region))
    (helliptic : ∀ point ∈ compact, (Elliptic.matrixCLM (coefficient point) :
      SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ compact, ∀ value : SpatialPoint, value ≠ 0 →
      0 < ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hregularizerNonzero : ∀ point ∈ compact, regularizer point ≠ 0) :
    EllipticPdes.HasWeakFDerivOn ⟨region, hregion⟩
      (fun point => weight point * RegularizedNorm.metricValue
        (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point) + forcing point)
      (metricSourceWeakDerivative coefficient vector regularizer weight forcing
        (fun first second => fderiv ℝ (fun point => coefficient point first second))
        vectorDerivative (fderiv ℝ regularizer) (fderiv ℝ weight) (fderiv ℝ forcing)) volume ∧
      MemLp (fun point => weight point * RegularizedNorm.metricValue
        (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point) + forcing point)
        2 (volume.restrict region) ∧
      MemLp (metricSourceWeakDerivative coefficient vector regularizer weight forcing
        (fun first second => fderiv ℝ (fun point => coefficient point first second))
        vectorDerivative (fderiv ℝ regularizer) (fderiv ℝ weight) (fderiv ℝ forcing))
        2 (volume.restrict region) := by
  classical
  let : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsubset).trans_lt hcompact.measure_lt_top⟩
  have hentry (first second : SpatialIndex) (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffAt ℝ 1 (fun other => coefficient other first second) point :=
    (tensorEntryMap first second).contDiff.contDiffAt.comp point (hcoefficient point hpoint)
  have hscalarWeak (function : SpatialPoint → ℝ)
      (hsmooth : ∀ point ∈ compact, ContDiffAt ℝ 1 function point) :
      EllipticPdes.HasWeakFDerivOn ⟨region, hregion⟩ function (fderiv ℝ function) volume :=
    EllipticPdes.hasWeakFDerivOn_fderiv
      (fun point hpoint => (hsmooth point (hsubset hpoint)).contDiffWithinAt)
  have hscalarL2 (function : SpatialPoint → ℝ)
      (hsmooth : ∀ point ∈ compact, ContDiffAt ℝ 1 function point) :
      MemLp (fderiv ℝ function) 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact hregion.measurableSet hcompact hsubset
      (fun point hpoint => (hsmooth point hpoint).continuousAt_fderiv one_ne_zero |>.continuousWithinAt) 2
  obtain ⟨baseBound, hbaseBound, hbase⟩ := exists_common_coordinate_source_bound compact hcompact
    coefficient weight regularizer forcing hcoefficient hweight hregularizer hforcing
  have hentryBound (first second : SpatialIndex) : ∃ bound : ℝ, ∀ point ∈ compact,
      |coefficient point first second| ≤ bound := by
    simpa only [Real.norm_eq_abs] using hcompact.exists_bound_of_continuousOn
      (fun point hpoint => (hentry first second point hpoint).continuousAt.continuousWithinAt)
  have hentryDerivativeBound (first second : SpatialIndex) : ∃ bound : ℝ, ∀ point ∈ compact,
      ‖fderiv ℝ (fun other => coefficient other first second) point‖ ≤ bound :=
    hcompact.exists_bound_of_continuousOn
      (fun point hpoint => (hentry first second point hpoint).continuousAt_fderiv one_ne_zero
        |>.continuousWithinAt)
  choose entryBound hentryBound using hentryBound
  choose derivativeBound hentryDerivativeBound using hentryDerivativeBound
  let bound := baseBound + (∑ first : SpatialIndex, ∑ second : SpatialIndex,
    (|entryBound first second| + |derivativeBound first second|))
  have hsumNonnegative : 0 ≤ ∑ first : SpatialIndex, ∑ second : SpatialIndex,
      (|entryBound first second| + |derivativeBound first second|) :=
    Finset.sum_nonneg (s := (Finset.univ : Finset SpatialIndex)) (fun _ _ =>
      Finset.sum_nonneg (s := (Finset.univ : Finset SpatialIndex)) (fun _ _ => by positivity))
  have hbound : 0 ≤ bound := add_nonneg hbaseBound hsumNonnegative
  have hbaseLe : baseBound ≤ bound := le_add_of_nonneg_right hsumNonnegative
  have hentryLe (first second : SpatialIndex) :
      |entryBound first second| ≤ bound ∧ |derivativeBound first second| ≤ bound := by
    have hinner := Finset.single_le_sum (s := (Finset.univ : Finset SpatialIndex))
      (f := fun next => |entryBound first next| + |derivativeBound first next|)
      (fun _ _ => by positivity) (Finset.mem_univ second)
    have houter := Finset.single_le_sum (s := (Finset.univ : Finset SpatialIndex))
      (f := fun row => ∑ next : SpatialIndex, (|entryBound row next| + |derivativeBound row next|))
      (fun _ _ => Finset.sum_nonneg (s := (Finset.univ : Finset SpatialIndex))
        (fun _ _ => by positivity)) (Finset.mem_univ first)
    dsimp only [bound]
    constructor <;> linarith [abs_nonneg (entryBound first second), abs_nonneg (derivativeBound first second)]
  have hoperatorContinuous : ContinuousOn
      (fun point => Elliptic.matrixCLM (coefficient point)) compact :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn
      (fun point hpoint => (hcoefficient point hpoint).continuousAt.continuousWithinAt)
  obtain ⟨ellipticity, hellipticity, hcoercive⟩ := Elliptic.exists_uniformlyElliptic_on_compact
    (fun point => Elliptic.matrixCLM (coefficient point)) compact hcompact hnonempty
    hoperatorContinuous helliptic hpositive
  have hregularizerContinuous : ContinuousOn regularizer compact :=
    fun point hpoint => (hregularizer point hpoint).continuousAt.continuousWithinAt
  have hsquare : ContinuousOn (fun point => regularizer point ^ 2) compact :=
    hregularizerContinuous.pow 2
  obtain ⟨minimum, hminimum, hminimal⟩ := hcompact.exists_isMinOn hnonempty hsquare
  let lower := regularizer minimum ^ 2
  have hlower : 0 < lower := sq_pos_of_ne_zero (hregularizerNonzero minimum hminimum)
  have hlowerBound (point : SpatialPoint) (hpoint : point ∈ compact) : lower ≤ regularizer point ^ 2 :=
    hminimal hpoint
  apply unbounded_metric_source_hasWeakFDerivOn coefficient vector regularizer weight forcing
    (fun first second => fderiv ℝ (fun point => coefficient point first second))
    vectorDerivative (fderiv ℝ regularizer) (fderiv ℝ weight) (fderiv ℝ forcing)
    (fun first second => hscalarWeak _ (hentry first second)) hvectorWeak
    (hscalarWeak _ hregularizer) (hscalarWeak _ hweight) (hscalarWeak _ hforcing)
    hvector (fun first second => hscalarL2 _ (hentry first second)) hvectorDerivative
    (hscalarL2 _ hregularizer) ellipticity bound lower hellipticity hbound hlower
  · intro first second
    exact (ae_restrict_mem hregion.measurableSet).mono fun point hpoint =>
      (hentryBound first second point (hsubset hpoint)).trans
        ((le_abs_self _).trans (hentryLe first second).1)
  · intro first second
    exact (ae_restrict_mem hregion.measurableSet).mono fun point hpoint =>
      (hentryDerivativeBound first second point (hsubset hpoint)).trans
        ((le_abs_self _).trans (hentryLe first second).2)
  · exact (ae_restrict_mem hregion.measurableSet).mono fun point hpoint =>
      (hbase point (hsubset hpoint)).1.trans hbaseLe
  · exact (ae_restrict_mem hregion.measurableSet).mono fun point hpoint =>
      (hbase point (hsubset hpoint)).2.2.2.2.1.trans hbaseLe
  · exact (ae_restrict_mem hregion.measurableSet).mono fun point hpoint => hlowerBound point (hsubset hpoint)
  · exact (ae_restrict_mem hregion.measurableSet).mono fun point hpoint =>
      (hbase point (hsubset hpoint)).2.2.1.trans hbaseLe
  · exact (ae_restrict_mem hregion.measurableSet).mono fun point hpoint =>
      (hbase point (hsubset hpoint)).2.2.2.2.2.2.1.trans hbaseLe
  · exact (ae_restrict_mem hregion.measurableSet).mono fun point hpoint =>
      (hbase point (hsubset hpoint)).2.2.2.2.2.1.trans hbaseLe
  · exact (ae_restrict_mem hregion.measurableSet).mono fun point hpoint =>
      (hbase point (hsubset hpoint)).2.2.2.1.trans hbaseLe
  · exact (ae_restrict_mem hregion.measurableSet).mono fun point hpoint =>
      (hbase point (hsubset hpoint)).2.2.2.2.2.2.2.trans hbaseLe
  · exact (ae_restrict_mem hregion.measurableSet).mono fun point hpoint => hcoercive.coercive point (hsubset hpoint)

end JSPPenrose.WeakRegularizedSource
