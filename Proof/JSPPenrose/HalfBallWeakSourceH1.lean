module

public import JSPPenrose.HalfBallSourceH2
public import JSPPenrose.ShiftedHalfBallSourceH2
public import JSPPenrose.C1SemilinearInteriorH3

/-!
A C1 scalar on the closed upper half-ball and its genuine L2 weak Hessian
give an H1 regularized source on the open upper half-ball. The first
derivatives of the scalar may have no classical second derivatives.

The compact coefficient and positivity arguments follow
`CoordinateWeakSourceH1`. Coefficient derivatives are taken within the
closed half-space, then identified with ordinary derivatives in its interior.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WeakRegularizedSource

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators NNReal ENNReal Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

theorem exists_halfBall_coordinate_metric_source_weak_H1
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (coefficient : TensorField) (weight regularizer forcing : SpatialPoint → ℝ)
    (vector : SpatialPoint → SpatialPoint)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hcoefficient : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 coefficient (closedUpperHalfSpace normal) point)
    (hweight : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 weight (closedUpperHalfSpace normal) point)
    (hregularizer : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 regularizer (closedUpperHalfSpace normal) point)
    (hforcing : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 forcing (closedUpperHalfSpace normal) point)
    (hvector : ContinuousOn vector (closedBall base radius ∩ closedUpperHalfSpace normal))
    (hvectorWeak : ∀ index, EllipticPdes.HasWeakFDerivOn
      ⟨openUpperHalfBall normal base radius, isOpen_openUpperHalfBall normal base radius⟩
      (fun point => vector point index) (vectorDerivative index) volume)
    (hvectorL2 : ∀ index, MemLp (vectorDerivative index) 2
      (volume.restrict (openUpperHalfBall normal base radius)))
    (hcoercive : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ∀ value : SpatialPoint, 0 ≤ ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      regularizer point ≠ 0)
    (scale : ℝ) (hscale : scale ≠ 0) :
    ∃ sourceDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ,
      EllipticPdes.HasWeakFDerivOn
        ⟨openUpperHalfBall normal base radius, isOpen_openUpperHalfBall normal base radius⟩
        (fun point => weight point * RegularizedNorm.metricValue
          (Elliptic.matrixCLM (coefficient point)) (vector point)
          (scale * regularizer point) + scale * forcing point) sourceDerivative volume ∧
      MemLp (fun point => weight point * RegularizedNorm.metricValue
          (Elliptic.matrixCLM (coefficient point)) (vector point)
          (scale * regularizer point) + scale * forcing point) 2
        (volume.restrict (openUpperHalfBall normal base radius)) ∧
      MemLp sourceDerivative 2 (volume.restrict (openUpperHalfBall normal base radius)) := by
  let region := openUpperHalfBall normal base radius
  let compact := closedBall base radius ∩ closedUpperHalfSpace normal
  let upper := closedUpperHalfSpace normal
  have hregion : IsOpen region := isOpen_openUpperHalfBall normal base radius
  have hcompact : IsCompact compact := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have hsubset : region ⊆ compact := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point normal
    exact (show 0 < point normal from hpoint.2).le
  let : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsubset).trans_lt hcompact.measure_lt_top⟩
  let entry (first second : SpatialIndex) (point : SpatialPoint) := coefficient point first second
  let vectorEntry (index : SpatialIndex) (point : SpatialPoint) := vector point index
  let scaledRegularizer (point : SpatialPoint) := scale * regularizer point
  let scaledForcing (point : SpatialPoint) := scale * forcing point
  have hentry (first second : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 1 (entry first second) upper point :=
    (tensorEntryMap first second).contDiff.contDiffAt.comp_contDiffWithinAt point (hcoefficient point hp)
  have hscaledRegularizer (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 1 scaledRegularizer upper point := contDiffWithinAt_const.mul (hregularizer point hp)
  have hscaledForcing (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 1 scaledForcing upper point := contDiffWithinAt_const.mul (hforcing point hp)
  have hscalarWeak (function : SpatialPoint → ℝ)
      (hsmooth : ∀ point ∈ compact, ContDiffWithinAt ℝ 1 function upper point) :
      EllipticPdes.HasWeakFDerivOn ⟨region, hregion⟩ function (fderivWithin ℝ function upper) volume := by
    have hclassical : ContDiffOn ℝ 1 function region := by
      intro point hpoint
      exact ((hsmooth point (hsubset hpoint)).contDiffAt
        (closedUpperHalfSpace_mem_nhds normal (show 0 < point normal from hpoint.2))).contDiffWithinAt
    apply (EllipticPdes.hasWeakFDerivOn_fderiv hclassical).congr_ae Filter.EventuallyEq.rfl
    filter_upwards [ae_restrict_mem hregion.measurableSet] with point hpoint
    exact (fderivWithin_of_mem_nhds
      (closedUpperHalfSpace_mem_nhds normal (show 0 < point normal from hpoint.2))).symm
  have hscalarDerivativeL2 (function : SpatialPoint → ℝ)
      (hsmooth : ∀ point ∈ compact, ContDiffWithinAt ℝ 1 function upper point) :
      MemLp (fderivWithin ℝ function upper) 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact hregion.measurableSet hcompact hsubset
      (fun point hp => ((hsmooth point hp).continuousWithinAt_fderivWithin
        (uniqueDiffOn_closedUpperHalfSpace normal) one_ne_zero hp.2).mono inter_subset_right) 2
  have hentryBounds : ∀ first second, ∃ bound : ℝ,
      ∀ point ∈ compact, |entry first second point| ≤ bound := by
    intro first second
    simpa only [Real.norm_eq_abs] using hcompact.exists_bound_of_continuousOn
      (fun point hp => (hentry first second point hp).continuousWithinAt.mono inter_subset_right)
  choose entryBound hentryBound using hentryBounds
  have hvectorBounds : ∀ index, ∃ bound : ℝ,
      ∀ point ∈ compact, |vectorEntry index point| ≤ bound := by
    intro index
    obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn
      ((EuclideanSpace.proj index).continuous.comp_continuousOn hvector)
    refine ⟨bound, ?_⟩
    intro point hpoint
    simpa only [vectorEntry, Function.comp_apply, PiLp.proj_apply,
      Real.norm_eq_abs] using hbound point hpoint
  choose vectorBound hvectorBound using hvectorBounds
  obtain ⟨regularizerBound, hregularizerBound⟩ := hcompact.exists_bound_of_continuousOn
    (fun point hp => (hscaledRegularizer point hp).continuousWithinAt.mono inter_subset_right)
  obtain ⟨weightBound, hweightBound⟩ := hcompact.exists_bound_of_continuousOn
    (fun point hp => (hweight point hp).continuousWithinAt.mono inter_subset_right)
  obtain ⟨forcingBound, hforcingBound⟩ := hcompact.exists_bound_of_continuousOn
    (fun point hp => (hscaledForcing point hp).continuousWithinAt.mono inter_subset_right)
  let bound : ℝ := (∑ first : SpatialIndex, ∑ second : SpatialIndex, |entryBound first second|) +
    (∑ index : SpatialIndex, |vectorBound index|) + |regularizerBound| + |weightBound| + |forcingBound|
  have hbound : 0 ≤ bound := by dsimp only [bound]; positivity
  have hentrySumNonnegative : 0 ≤ ∑ first : SpatialIndex, ∑ second : SpatialIndex,
      |entryBound first second| :=
    Finset.sum_nonneg (s := (Finset.univ : Finset SpatialIndex)) (fun first _ =>
      Finset.sum_nonneg (s := (Finset.univ : Finset SpatialIndex)) (fun second _ => abs_nonneg _))
  have hvectorSumNonnegative : 0 ≤ ∑ index : SpatialIndex, |vectorBound index| :=
    Finset.sum_nonneg (s := (Finset.univ : Finset SpatialIndex)) (fun index _ => abs_nonneg _)
  have hentryLe (first second : SpatialIndex) : entryBound first second ≤ bound := by
    have hfirst : |entryBound first second| ≤ ∑ index : SpatialIndex, |entryBound first index| :=
      Finset.single_le_sum (s := (Finset.univ : Finset SpatialIndex))
        (f := fun index => |entryBound first index|)
        (fun index _ => abs_nonneg _) (Finset.mem_univ second)
    have hsecond : (∑ next : SpatialIndex, |entryBound first next|) ≤
        ∑ index : SpatialIndex, ∑ next : SpatialIndex, |entryBound index next| :=
      Finset.single_le_sum (s := (Finset.univ : Finset SpatialIndex))
        (f := fun index => ∑ next : SpatialIndex, |entryBound index next|)
        (fun index _ => Finset.sum_nonneg (s := (Finset.univ : Finset SpatialIndex))
          (fun next _ => abs_nonneg _)) (Finset.mem_univ first)
    dsimp only [bound]
    nlinarith [le_abs_self (entryBound first second), hvectorSumNonnegative,
      abs_nonneg regularizerBound, abs_nonneg weightBound, abs_nonneg forcingBound]
  have hvectorLe (index : SpatialIndex) : vectorBound index ≤ bound := by
    have hsingle : |vectorBound index| ≤ ∑ next : SpatialIndex, |vectorBound next| :=
      Finset.single_le_sum (s := (Finset.univ : Finset SpatialIndex))
        (f := fun next => |vectorBound next|)
        (fun next _ => abs_nonneg _) (Finset.mem_univ index)
    dsimp only [bound]
    nlinarith [le_abs_self (vectorBound index), hentrySumNonnegative,
      abs_nonneg regularizerBound, abs_nonneg weightBound, abs_nonneg forcingBound]
  have hscalarLe : regularizerBound ≤ bound ∧ weightBound ≤ bound ∧ forcingBound ≤ bound := by
    dsimp only [bound]
    constructor
    · linarith [le_abs_self regularizerBound, abs_nonneg weightBound, abs_nonneg forcingBound]
    constructor
    · linarith [le_abs_self weightBound, abs_nonneg regularizerBound, abs_nonneg forcingBound]
    · linarith [le_abs_self forcingBound, abs_nonneg regularizerBound, abs_nonneg weightBound]
  have hregularizerSquare : ContinuousOn (fun point => scaledRegularizer point ^ 2) compact :=
    fun point hp => (hscaledRegularizer point hp).continuousWithinAt.pow 2 |>.mono inter_subset_right
  obtain ⟨lower, hlower, hlowerBound⟩ := hcompact.exists_forall_le' hregularizerSquare
    (fun point hp => sq_pos_of_ne_zero (mul_ne_zero hscale (hregularizerNonzero point hp)))
  have hresult := exists_regularized_quadratic_source_weak_H1
    (Ω := ⟨region, hregion⟩) entry vectorEntry scaledRegularizer weight scaledForcing
    (fun first second => fderivWithin ℝ (entry first second) upper) vectorDerivative
    (fderivWithin ℝ scaledRegularizer upper) (fderivWithin ℝ weight upper)
    (fderivWithin ℝ scaledForcing upper)
    (fun first second => hscalarWeak _ (hentry first second)) hvectorWeak
    (hscalarWeak _ hscaledRegularizer) (hscalarWeak _ hweight) (hscalarWeak _ hscaledForcing)
    (fun first second => hscalarDerivativeL2 _ (hentry first second)) hvectorL2
    (hscalarDerivativeL2 _ hscaledRegularizer) (hscalarDerivativeL2 _ hweight)
    (hscalarDerivativeL2 _ hscaledForcing) bound lower hbound hlower
    (fun first second => (ae_restrict_mem hregion.measurableSet).mono fun point hp =>
      (hentryBound first second point (hsubset hp)).trans (hentryLe first second))
    (fun index => (ae_restrict_mem hregion.measurableSet).mono fun point hp =>
      (hvectorBound index point (hsubset hp)).trans (hvectorLe index))
    ((ae_restrict_mem hregion.measurableSet).mono fun point hp =>
      (hregularizerBound point (hsubset hp)).trans hscalarLe.1)
    ((ae_restrict_mem hregion.measurableSet).mono fun point hp =>
      (hweightBound point (hsubset hp)).trans hscalarLe.2.1)
    ((ae_restrict_mem hregion.measurableSet).mono fun point hp =>
      (hforcingBound point (hsubset hp)).trans hscalarLe.2.2)
    ((ae_restrict_mem hregion.measurableSet).mono fun point hp => by
      change lower ≤ (∑ first, ∑ second,
        coefficient point first second * vector point first * vector point second) + scaledRegularizer point ^ 2
      rw [coordinate_quadratic_eq_inner]
      exact (hlowerBound point (hsubset hp)).trans
        (le_add_of_nonneg_left (hcoercive point (hsubset hp) (vector point))))
  simpa only [entry, vectorEntry, scaledRegularizer, scaledForcing,
    coordinate_quadratic_eq_inner, RegularizedNorm.metricValue, TopologicalSpace.Opens.coe_mk] using hresult

theorem exists_halfBall_C1_source_weak_H1
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (coefficient : TensorField) (weight regularizer forcing function : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 coefficient (closedUpperHalfSpace normal) point)
    (hweight : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 weight (closedUpperHalfSpace normal) point)
    (hregularizer : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 regularizer (closedUpperHalfSpace normal) point)
    (hforcing : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 forcing (closedUpperHalfSpace normal) point)
    (hfunction : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 function (closedUpperHalfSpace normal) point)
    (hessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hhessian : ∀ first, HasWeakGradOn (openUpperHalfBall normal base radius)
      (withinPartial normal first function) (hessian first))
    (hhessianL2 : ∀ first second, MemLp (hessian first second) 2
      (volume.restrict (openUpperHalfBall normal base radius)))
    (hcoercive : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ∀ value : SpatialPoint, 0 ≤ ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      regularizer point ≠ 0)
    (scale : ℝ) (hscale : scale ≠ 0) :
    ∃ sourceDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ,
      EllipticPdes.HasWeakFDerivOn
        ⟨openUpperHalfBall normal base radius, isOpen_openUpperHalfBall normal base radius⟩
        (RegularizedNorm.weightedCoordinateSourceWithin (closedUpperHalfSpace normal)
          coefficient weight regularizer forcing function scale) sourceDerivative volume ∧
      MemLp (RegularizedNorm.weightedCoordinateSourceWithin (closedUpperHalfSpace normal)
          coefficient weight regularizer forcing function scale) 2
        (volume.restrict (openUpperHalfBall normal base radius)) ∧
      MemLp sourceDerivative 2 (volume.restrict (openUpperHalfBall normal base radius)) := by
  let region := openUpperHalfBall normal base radius
  let compact := closedBall base radius ∩ closedUpperHalfSpace normal
  have hopen : IsOpen region := isOpen_openUpperHalfBall normal base radius
  have hsubset : region ⊆ compact := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point normal
    exact (show 0 < point normal from hpoint.2).le
  have hgradient : ContinuousOn (gradientWithin function (closedUpperHalfSpace normal)) compact := by
    change ContinuousOn (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderivWithin ℝ function (closedUpperHalfSpace normal) point)) compact
    apply (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
    intro point hpoint
    exact ((hfunction point hpoint).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace normal) one_ne_zero hpoint.2).mono inter_subset_right
  have hpartialContinuous (index : SpatialIndex) :
      ContinuousOn (withinPartial normal index function) compact :=
    fun point hpoint => (((hfunction point hpoint).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace normal) one_ne_zero hpoint.2).clm_apply
        continuousWithinAt_const).mono inter_subset_right
  have hgradientWeak (index : SpatialIndex) :
      EllipticPdes.HasWeakFDerivOn ⟨region, hopen⟩
        (fun point => gradientWithin function (closedUpperHalfSpace normal) point index)
        (gradCLM (hessian index)) volume := by
    have hpartial : (fun point => gradientWithin function (closedUpperHalfSpace normal) point index) =
        withinPartial normal index function := by
      funext point
      exact gradientWithin_coordinate_apply normal function point index
    rw [hpartial]
    apply (hasWeakGradOn_iff_hasWeakFDerivOn hopen
      ((hpartialContinuous index).mono hsubset |>.locallyIntegrableOn hopen.measurableSet)
      (fun second => locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hhessianL2 index second).locallyIntegrable (by norm_num)))).mp
    exact hhessian index
  have hresult := exists_halfBall_coordinate_metric_source_weak_H1 normal base radius
    coefficient weight regularizer forcing (gradientWithin function (closedUpperHalfSpace normal))
    (fun index => gradCLM (hessian index)) hcoefficient hweight hregularizer hforcing
    hgradient hgradientWeak (fun index => (memLp_gradCLM_of_forall (by norm_num) (hhessianL2 index)).1)
    hcoercive hregularizerNonzero scale hscale
  change ∃ sourceDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ,
    EllipticPdes.HasWeakFDerivOn
      ⟨openUpperHalfBall normal base radius, isOpen_openUpperHalfBall normal base radius⟩
      (fun point => weight point * RegularizedNorm.metricValue
        (Elliptic.matrixCLM (coefficient point))
        (gradientWithin function (closedUpperHalfSpace normal) point)
        (scale * regularizer point) + scale * forcing point) sourceDerivative volume ∧
    MemLp (fun point => weight point * RegularizedNorm.metricValue
        (Elliptic.matrixCLM (coefficient point))
        (gradientWithin function (closedUpperHalfSpace normal) point)
        (scale * regularizer point) + scale * forcing point) 2
      (volume.restrict (openUpperHalfBall normal base radius)) ∧
    MemLp sourceDerivative 2 (volume.restrict (openUpperHalfBall normal base radius))
  exact hresult

theorem exists_halfBall_C1_shifted_source_weak_H1
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (coefficient : TensorField) (weight regularizer forcing lift function : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 coefficient (closedUpperHalfSpace normal) point)
    (hweight : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 weight (closedUpperHalfSpace normal) point)
    (hregularizer : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 regularizer (closedUpperHalfSpace normal) point)
    (hforcing : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 forcing (closedUpperHalfSpace normal) point)
    (hlift : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 lift (closedUpperHalfSpace normal) point)
    (hfunction : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 function (closedUpperHalfSpace normal) point)
    (hessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hhessian : ∀ first, HasWeakGradOn (openUpperHalfBall normal base radius)
      (withinPartial normal first function) (hessian first))
    (hhessianL2 : ∀ first second, MemLp (hessian first second) 2
      (volume.restrict (openUpperHalfBall normal base radius)))
    (hcoercive : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ∀ value : SpatialPoint, 0 ≤ ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      regularizer point ≠ 0)
    (scale : ℝ) (hscale : scale ≠ 0) :
    ∃ sourceDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ,
      EllipticPdes.HasWeakFDerivOn
        ⟨openUpperHalfBall normal base radius, isOpen_openUpperHalfBall normal base radius⟩
        (RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace normal)
          coefficient weight regularizer forcing lift function scale) sourceDerivative volume ∧
      MemLp (RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace normal)
          coefficient weight regularizer forcing lift function scale) 2
        (volume.restrict (openUpperHalfBall normal base radius)) ∧
      MemLp sourceDerivative 2 (volume.restrict (openUpperHalfBall normal base radius)) := by
  let region := openUpperHalfBall normal base radius
  let compact := closedBall base radius ∩ closedUpperHalfSpace normal
  let upper := closedUpperHalfSpace normal
  let shifted := fun point => function point + scale * lift point
  let shiftedHessian (first second : SpatialIndex) (point : SpatialPoint) :=
    hessian first second point + scale * withinPartial normal second (withinPartial normal first lift) point
  have hopen : IsOpen region := isOpen_openUpperHalfBall normal base radius
  have hcompact : IsCompact compact := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have hsubset : region ⊆ compact := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point normal
    exact (show 0 < point normal from hpoint.2).le
  have hshifted (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 1 shifted upper point :=
    (hfunction point hpoint).add (contDiffWithinAt_const.mul ((hlift point hpoint).of_le (by norm_num)))
  have hliftFirst (first : SpatialIndex) (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 1 (withinPartial normal first lift) upper point :=
    ((hlift point hpoint).fderivWithin_right (uniqueDiffOn_closedUpperHalfSpace normal)
      (by norm_num) hpoint.2).clm_apply contDiffWithinAt_const
  have hliftSecondContinuous (first second : SpatialIndex) :
      ContinuousOn (withinPartial normal second (withinPartial normal first lift)) compact :=
    fun point hpoint => (((hliftFirst first point hpoint).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace normal) one_ne_zero hpoint.2).clm_apply
        continuousWithinAt_const).mono inter_subset_right
  have hshiftedHessianL2 (first second : SpatialIndex) :
      MemLp (shiftedHessian first second) 2 (volume.restrict region) :=
    (hhessianL2 first second).add
      ((memLp_of_continuousOn_compact hopen.measurableSet hcompact hsubset
        (hliftSecondContinuous first second) 2).const_mul scale)
  have hliftWeak (first : SpatialIndex) : HasWeakGradOn region (withinPartial normal first lift)
      (fun second => withinPartial normal second (withinPartial normal first lift)) := by
    have hregular : ContDiffOn ℝ 1 (withinPartial normal first lift) region := by
      intro point hpoint
      exact ((hliftFirst first point (hsubset hpoint)).contDiffAt
        (closedUpperHalfSpace_mem_nhds normal (show 0 < point normal from hpoint.2))).contDiffWithinAt
    apply (hasWeakGradOn_of_coordinate_contDiffOn hopen hregular).congr_ae Filter.EventuallyEq.rfl
    intro second
    filter_upwards [ae_restrict_mem hopen.measurableSet] with point hpoint
    rw [withinPartial_eq_partialDerivative normal second _
      (show 0 < point normal from hpoint.2)]
    rfl
  have hfirstMem (first : SpatialIndex) : MemLp (withinPartial normal first function) 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact hopen.measurableSet hcompact hsubset
      (fun point hpoint => (((hfunction point hpoint).continuousWithinAt_fderivWithin
        (uniqueDiffOn_closedUpperHalfSpace normal) one_ne_zero hpoint.2).clm_apply
          continuousWithinAt_const).mono inter_subset_right) 2
  have hliftFirstMem (first : SpatialIndex) : MemLp (withinPartial normal first lift) 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact hopen.measurableSet hcompact hsubset
      (fun point hpoint => (hliftFirst first point hpoint).continuousWithinAt.mono inter_subset_right) 2
  have hliftSecondMem (first second : SpatialIndex) :
      MemLp (withinPartial normal second (withinPartial normal first lift)) 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact hopen.measurableSet hcompact hsubset (hliftSecondContinuous first second) 2
  let : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsubset).trans_lt hcompact.measure_lt_top⟩
  have hshiftedWeak (first : SpatialIndex) : HasWeakGradOn region (withinPartial normal first shifted)
      (shiftedHessian first) := by
    have hsum := HasWeakGradOn.add ((hfirstMem first).integrable (by norm_num))
      (((hliftFirstMem first).const_mul scale).integrable (by norm_num))
      (fun second => (hhessianL2 first second).integrable (by norm_num))
      (fun second => ((hliftSecondMem first second).const_mul scale).integrable (by norm_num))
      (hhessian first) ((hliftWeak first).const_mul scale)
    apply hsum.congr_ae _ (fun _ => Filter.EventuallyEq.rfl)
    filter_upwards [ae_restrict_mem hopen.measurableSet] with point hpoint
    exact (withinPartial_affine_lift normal first function lift scale (hsubset hpoint).2
      (hfunction point (hsubset hpoint)) ((hlift point (hsubset hpoint)).of_le (by norm_num))).symm
  exact exists_halfBall_C1_source_weak_H1 normal base radius coefficient weight regularizer forcing shifted
    hcoefficient hweight hregularizer hforcing hshifted shiftedHessian hshiftedWeak hshiftedHessianL2
    hcoercive hregularizerNonzero scale hscale

theorem exists_reflected_halfBall_C1_shifted_source_weak_H1
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (coefficient : TensorField) (weight regularizer forcing lift function : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 coefficient (closedUpperHalfSpace normal) point)
    (hweight : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 weight (closedUpperHalfSpace normal) point)
    (hregularizer : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 regularizer (closedUpperHalfSpace normal) point)
    (hforcing : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 forcing (closedUpperHalfSpace normal) point)
    (hlift : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 lift (closedUpperHalfSpace normal) point)
    (hfunction : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 function (closedUpperHalfSpace normal) point)
    (hessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hhessian : ∀ first, HasWeakGradOn (openUpperHalfBall normal base outerRadius)
      (withinPartial normal first function) (hessian first))
    (hhessianL2 : ∀ first second, MemLp (hessian first second) 2
      (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (hcoercive : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ∀ value : SpatialPoint, 0 ≤ ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      regularizer point ≠ 0)
    (scale : ℝ) (hscale : scale ≠ 0) :
    let source := RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace normal)
      coefficient weight regularizer forcing lift function scale
    ∃ sourceGradient : SpatialIndex → SpatialPoint → ℝ,
      HasWeakGradOn (ball base radius) (evenExtension normal source) sourceGradient ∧
      MemLp (evenExtension normal source) 2 (volume.restrict (ball base radius)) ∧
      ∀ index, MemLp (sourceGradient index) 2 (volume.restrict (ball base radius)) := by
  dsimp only
  let source := RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace normal)
    coefficient weight regularizer forcing lift function scale
  obtain ⟨derivative, hweak, hsourceL2, hderivativeL2⟩ :=
    exists_halfBall_C1_shifted_source_weak_H1 normal base outerRadius coefficient weight regularizer forcing
      lift function hcoefficient hweight hregularizer hforcing hlift hfunction hessian hhessian hhessianL2
      hcoercive hregularizerNonzero scale hscale
  obtain ⟨upperGradient, hgradientL2, hgradientWeak⟩ :=
    exists_L2_coordinate_weak_gradient (openUpperHalfBall normal base outerRadius)
      (isOpen_openUpperHalfBall normal base outerRadius) source derivative hderivativeL2 hweak
  have hreflectedWeak := hasWeakGradOn_evenExtension_on_innerBall normal base hbase
    outerRadius radius hradius hradii hsourceL2 hgradientL2 hgradientWeak
  have hsubset : openUpperHalfBall normal base radius ⊆ openUpperHalfBall normal base outerRadius :=
    inter_subset_inter_left _ (ball_subset_ball hradii.le)
  have hreflectedL2 := (memLp_evenExtension_norm_sq_on_ball normal radius base hbase
    (hsourceL2.mono_measure (Measure.restrict_mono hsubset le_rfl))).choose
  refine ⟨gradientExtension normal upperGradient, hreflectedWeak, hreflectedL2, ?_⟩
  intro index
  exact (memLp_gradientExtension_norm_sq_on_ball normal index radius base hbase upperGradient
    ((hgradientL2 index).mono_measure (Measure.restrict_mono hsubset le_rfl))).choose

end

end JSPPenrose.WeakRegularizedSource
