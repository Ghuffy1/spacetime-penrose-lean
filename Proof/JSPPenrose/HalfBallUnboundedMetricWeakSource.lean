module

public import JSPPenrose.UnboundedMetricWeakSource
public import JSPPenrose.ShearedScalarSourceGeometry
public import JSPPenrose.WeakH1EvenExtension
public import JSPPenrose.C1SemilinearInteriorH3

/-!
One-sided C1 coefficients and a genuine H1 vector give an H1 metric
source on an upper half-ball. Compactness bounds the fixed coefficients
and their within derivatives. The vector is allowed to be unbounded.

The source then has a genuine weak H1 even extension on smaller balls.
The regularizer and forcing may already include a fixed nonzero scale.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.WeakRegularizedSource

open NeumannReflection
open EllipticPdes.Sobolev EllipticPdes.Embedding

theorem halfBall_unbounded_metric_source_hasWeakFDerivOn
    (base : SpatialPoint) (hbase : base 0 = 0) (radius : ℝ) (hradius : 0 < radius)
    (coefficient : TensorField) (weight regularizer forcing : SpatialPoint → ℝ)
    (vector : SpatialPoint → SpatialPoint)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hcoefficient : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 coefficient (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hweight : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 weight (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hregularizer : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 regularizer (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hforcing : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 forcing (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hvector : MemLp vector 2 (volume.restrict (openUpperHalfBall 0 base radius)))
    (hvectorWeak : ∀ index, EllipticPdes.HasWeakFDerivOn
      ⟨openUpperHalfBall 0 base radius, isOpen_openUpperHalfBall 0 base radius⟩
      (fun point => vector point index) (vectorDerivative index) volume)
    (hvectorDerivative : ∀ index, MemLp (vectorDerivative index) 2
      (volume.restrict (openUpperHalfBall 0 base radius)))
    (helliptic : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      (Elliptic.matrixCLM (coefficient point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ∀ value : SpatialPoint, value ≠ 0 → 0 < ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      regularizer point ≠ 0) :
    EllipticPdes.HasWeakFDerivOn
      ⟨openUpperHalfBall 0 base radius, isOpen_openUpperHalfBall 0 base radius⟩
      (fun point => weight point * RegularizedNorm.metricValue
        (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point) + forcing point)
      (metricSourceWeakDerivative coefficient vector regularizer weight forcing
        (fun first second => fderivWithin ℝ (fun point => coefficient point first second)
          (closedUpperHalfSpace (0 : SpatialIndex)))
        vectorDerivative (fderivWithin ℝ regularizer (closedUpperHalfSpace (0 : SpatialIndex)))
        (fderivWithin ℝ weight (closedUpperHalfSpace (0 : SpatialIndex)))
        (fderivWithin ℝ forcing (closedUpperHalfSpace (0 : SpatialIndex)))) volume ∧
      MemLp (fun point => weight point * RegularizedNorm.metricValue
        (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point) + forcing point)
        2 (volume.restrict (openUpperHalfBall 0 base radius)) ∧
      MemLp (metricSourceWeakDerivative coefficient vector regularizer weight forcing
        (fun first second => fderivWithin ℝ (fun point => coefficient point first second)
          (closedUpperHalfSpace (0 : SpatialIndex)))
        vectorDerivative (fderivWithin ℝ regularizer (closedUpperHalfSpace (0 : SpatialIndex)))
        (fderivWithin ℝ weight (closedUpperHalfSpace (0 : SpatialIndex)))
        (fderivWithin ℝ forcing (closedUpperHalfSpace (0 : SpatialIndex))))
        2 (volume.restrict (openUpperHalfBall 0 base radius)) := by
  classical
  let region := openUpperHalfBall 0 base radius
  let upper := closedUpperHalfSpace (0 : SpatialIndex)
  let compact := closedBall base radius ∩ upper
  have hregion : IsOpen region := isOpen_openUpperHalfBall 0 base radius
  have hcompact : IsCompact compact := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hnonempty : compact.Nonempty := ⟨base, mem_closedBall_self hradius.le, by
    change 0 ≤ base 0
    rw [hbase]⟩
  have hsubset : region ⊆ compact := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point 0
    exact (show 0 < point 0 from hpoint.2).le
  let : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsubset).trans_lt hcompact.measure_lt_top⟩
  have hentry (first second : SpatialIndex) (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 1 (fun other => coefficient other first second) upper point :=
    (tensorEntryMap first second).contDiff.contDiffAt.comp_contDiffWithinAt point (hcoefficient point hpoint)
  have hscalarWeak (function : SpatialPoint → ℝ)
      (hsmooth : ∀ point ∈ compact, ContDiffWithinAt ℝ 1 function upper point) :
      EllipticPdes.HasWeakFDerivOn ⟨region, hregion⟩ function (fderivWithin ℝ function upper) volume := by
    have hclassical : ContDiffOn ℝ 1 function region := by
      intro point hpoint
      exact ((hsmooth point (hsubset hpoint)).contDiffAt
        (closedUpperHalfSpace_mem_nhds 0 (show 0 < point 0 from hpoint.2))).contDiffWithinAt
    apply (EllipticPdes.hasWeakFDerivOn_fderiv hclassical).congr_ae Filter.EventuallyEq.rfl
    filter_upwards [ae_restrict_mem hregion.measurableSet] with point hpoint
    exact (fderivWithin_of_mem_nhds
      (closedUpperHalfSpace_mem_nhds 0 (show 0 < point 0 from hpoint.2))).symm
  have hscalarL2 (function : SpatialPoint → ℝ)
      (hsmooth : ∀ point ∈ compact, ContDiffWithinAt ℝ 1 function upper point) :
      MemLp (fderivWithin ℝ function upper) 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact hregion.measurableSet hcompact hsubset
      (fun point hp => ((hsmooth point hp).continuousWithinAt_fderivWithin
        (uniqueDiffOn_closedUpperHalfSpace 0) one_ne_zero hp.2).mono inter_subset_right) 2
  obtain ⟨baseBound, hbaseBound, hbaseBounds⟩ := exists_common_upper_coordinate_source_bound base radius
    coefficient weight regularizer forcing hcoefficient hweight hregularizer hforcing
  have hentryBound (first second : SpatialIndex) : ∃ bound : ℝ, ∀ point ∈ compact,
      |coefficient point first second| ≤ bound := by
    simpa only [Real.norm_eq_abs] using hcompact.exists_bound_of_continuousOn
      (fun point hp => (hentry first second point hp).continuousWithinAt.mono inter_subset_right)
  have hentryDerivativeBound (first second : SpatialIndex) : ∃ bound : ℝ, ∀ point ∈ compact,
      ‖fderivWithin ℝ (fun other => coefficient other first second) upper point‖ ≤ bound :=
    hcompact.exists_bound_of_continuousOn
      (fun point hp => ((hentry first second point hp).continuousWithinAt_fderivWithin
        (uniqueDiffOn_closedUpperHalfSpace 0) one_ne_zero hp.2).mono inter_subset_right)
  choose entryBound hentryBound using hentryBound
  choose derivativeBound hentryDerivativeBound using hentryDerivativeBound
  let bound := baseBound + (∑ first : SpatialIndex, ∑ second : SpatialIndex,
    (|entryBound first second| + |derivativeBound first second|))
  have hsumNonnegative : 0 ≤ ∑ first : SpatialIndex, ∑ second : SpatialIndex,
      (|entryBound first second| + |derivativeBound first second|) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
  have hbound : 0 ≤ bound := add_nonneg hbaseBound hsumNonnegative
  have hbaseLe : baseBound ≤ bound := le_add_of_nonneg_right hsumNonnegative
  have hentryLe (first second : SpatialIndex) :
      |entryBound first second| ≤ bound ∧ |derivativeBound first second| ≤ bound := by
    have hinner := Finset.single_le_sum (s := (Finset.univ : Finset SpatialIndex))
      (f := fun next => |entryBound first next| + |derivativeBound first next|)
      (fun _ _ => by positivity) (Finset.mem_univ second)
    have houter := Finset.single_le_sum (s := (Finset.univ : Finset SpatialIndex))
      (f := fun row => ∑ next : SpatialIndex, (|entryBound row next| + |derivativeBound row next|))
      (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (Finset.mem_univ first)
    dsimp only [bound]
    constructor <;> linarith [abs_nonneg (entryBound first second), abs_nonneg (derivativeBound first second)]
  have hoperatorContinuous : ContinuousOn (fun point => Elliptic.matrixCLM (coefficient point)) compact :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn
      (fun point hp => (hcoefficient point hp).continuousWithinAt.mono inter_subset_right)
  obtain ⟨ellipticity, hellipticity, hcoercive⟩ := Elliptic.exists_uniformlyElliptic_on_compact
    (fun point => Elliptic.matrixCLM (coefficient point)) compact hcompact hnonempty
    hoperatorContinuous helliptic hpositive
  have hregularizerContinuous : ContinuousOn regularizer compact :=
    fun point hp => (hregularizer point hp).continuousWithinAt.mono inter_subset_right
  have hsquare : ContinuousOn (fun point => regularizer point ^ 2) compact :=
    hregularizerContinuous.pow 2
  obtain ⟨minimum, hminimum, hminimal⟩ := hcompact.exists_isMinOn hnonempty hsquare
  let lower := regularizer minimum ^ 2
  have hlower : 0 < lower := sq_pos_of_ne_zero (hregularizerNonzero minimum hminimum)
  have hlowerBound (point : SpatialPoint) (hpoint : point ∈ compact) : lower ≤ regularizer point ^ 2 :=
    hminimal hpoint
  apply unbounded_metric_source_hasWeakFDerivOn coefficient vector regularizer weight forcing
    (fun first second => fderivWithin ℝ (fun point => coefficient point first second) upper)
    vectorDerivative (fderivWithin ℝ regularizer upper) (fderivWithin ℝ weight upper)
    (fderivWithin ℝ forcing upper)
    (fun first second => hscalarWeak _ (hentry first second)) hvectorWeak
    (hscalarWeak _ hregularizer) (hscalarWeak _ hweight) (hscalarWeak _ hforcing)
    hvector (fun first second => hscalarL2 _ (hentry first second)) hvectorDerivative
    (hscalarL2 _ hregularizer) ellipticity bound lower hellipticity hbound hlower
  · intro first second
    exact (ae_restrict_mem hregion.measurableSet).mono fun point hp =>
      (hentryBound first second point (hsubset hp)).trans
        ((le_abs_self _).trans (hentryLe first second).1)
  · intro first second
    exact (ae_restrict_mem hregion.measurableSet).mono fun point hp =>
      (hentryDerivativeBound first second point (hsubset hp)).trans
        ((le_abs_self _).trans (hentryLe first second).2)
  · exact (ae_restrict_mem hregion.measurableSet).mono fun point hp =>
      (hbaseBounds point hp).1.trans hbaseLe
  · exact (ae_restrict_mem hregion.measurableSet).mono fun point hp =>
      (hbaseBounds point hp).2.2.2.2.1.trans hbaseLe
  · exact (ae_restrict_mem hregion.measurableSet).mono fun point hp => hlowerBound point (hsubset hp)
  · exact (ae_restrict_mem hregion.measurableSet).mono fun point hp =>
      (hbaseBounds point hp).2.2.1.trans hbaseLe
  · exact (ae_restrict_mem hregion.measurableSet).mono fun point hp =>
      (hbaseBounds point hp).2.2.2.2.2.2.1.trans hbaseLe
  · filter_upwards [ae_restrict_mem hregion.measurableSet] with point hp
    rw [fderivWithin_of_mem_nhds (closedUpperHalfSpace_mem_nhds 0 (show 0 < point 0 from hp.2))]
    exact (hbaseBounds point hp).2.2.2.2.2.1.trans hbaseLe
  · filter_upwards [ae_restrict_mem hregion.measurableSet] with point hp
    rw [fderivWithin_of_mem_nhds (closedUpperHalfSpace_mem_nhds 0 (show 0 < point 0 from hp.2))]
    exact (hbaseBounds point hp).2.2.2.1.trans hbaseLe
  · filter_upwards [ae_restrict_mem hregion.measurableSet] with point hp
    rw [fderivWithin_of_mem_nhds (closedUpperHalfSpace_mem_nhds 0 (show 0 < point 0 from hp.2))]
    exact (hbaseBounds point hp).2.2.2.2.2.2.2.trans hbaseLe
  · exact (ae_restrict_mem hregion.measurableSet).mono fun point hp => hcoercive.coercive point (hsubset hp)

theorem exists_reflected_halfBall_unbounded_metric_source_weak_H1
    (base : SpatialPoint) (hbase : base 0 = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (coefficient : TensorField) (weight regularizer forcing : SpatialPoint → ℝ)
    (vector : SpatialPoint → SpatialPoint)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hcoefficient : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 coefficient (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hweight : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 weight (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hregularizer : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 regularizer (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hforcing : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 forcing (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hvector : MemLp vector 2 (volume.restrict (openUpperHalfBall 0 base outerRadius)))
    (hvectorWeak : ∀ index, EllipticPdes.HasWeakFDerivOn
      ⟨openUpperHalfBall 0 base outerRadius, isOpen_openUpperHalfBall 0 base outerRadius⟩
      (fun point => vector point index) (vectorDerivative index) volume)
    (hvectorDerivative : ∀ index, MemLp (vectorDerivative index) 2
      (volume.restrict (openUpperHalfBall 0 base outerRadius)))
    (helliptic : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      (Elliptic.matrixCLM (coefficient point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ∀ value : SpatialPoint, value ≠ 0 → 0 < ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      regularizer point ≠ 0) :
    let source := fun point => weight point * RegularizedNorm.metricValue
      (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point) + forcing point
    ∃ sourceGradient : SpatialIndex → SpatialPoint → ℝ,
      HasWeakGradOn (ball base radius) (evenExtension 0 source) sourceGradient ∧
      MemLp (evenExtension 0 source) 2 (volume.restrict (ball base radius)) ∧
      ∀ index, MemLp (sourceGradient index) 2 (volume.restrict (ball base radius)) := by
  dsimp only
  let source := fun point => weight point * RegularizedNorm.metricValue
    (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point) + forcing point
  obtain ⟨hweak, hsourceL2, hderivativeL2⟩ :=
    halfBall_unbounded_metric_source_hasWeakFDerivOn base hbase outerRadius (hradius.trans hradii)
      coefficient weight regularizer forcing vector vectorDerivative hcoefficient hweight hregularizer
      hforcing hvector hvectorWeak hvectorDerivative helliptic hpositive hregularizerNonzero
  obtain ⟨upperGradient, hgradientL2, hgradientWeak⟩ :=
    exists_L2_coordinate_weak_gradient (openUpperHalfBall 0 base outerRadius)
      (isOpen_openUpperHalfBall 0 base outerRadius) source _ hderivativeL2 hweak
  have hreflectedWeak := hasWeakGradOn_evenExtension_on_innerBall 0 base hbase
    outerRadius radius hradius hradii hsourceL2 hgradientL2 hgradientWeak
  have hsubset : openUpperHalfBall 0 base radius ⊆ openUpperHalfBall 0 base outerRadius :=
    inter_subset_inter_left _ (ball_subset_ball hradii.le)
  have hreflectedL2 := (memLp_evenExtension_norm_sq_on_ball 0 radius base hbase
    (hsourceL2.mono_measure (Measure.restrict_mono hsubset le_rfl))).choose
  refine ⟨gradientExtension 0 upperGradient, hreflectedWeak, hreflectedL2, ?_⟩
  intro index
  exact (memLp_gradientExtension_norm_sq_on_ball 0 index radius base hbase upperGradient
    ((hgradientL2 index).mono_measure (Measure.restrict_mono hsubset le_rfl))).choose

end JSPPenrose.WeakRegularizedSource
