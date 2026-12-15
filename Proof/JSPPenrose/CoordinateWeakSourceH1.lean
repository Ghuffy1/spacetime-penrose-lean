module

public import JSPPenrose.WeakRegularizedSourceH1
public import JSPPenrose.ScalarSourceH1
public import EllipticPdes.Embedding.Morrey

/-!
The actual coordinate regularized source of a C1 scalar has an L2 weak
gradient once local H2 regularity supplies weak derivatives of its first
partials. All fixed coefficient derivative bounds and the positive
radicand margin are obtained by compactness.

The regularization scale is fixed and nonzero. No uniformity as that scale
tends to zero is asserted here.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.WeakRegularizedSource

open EllipticPdes.Embedding EllipticPdes.Sobolev

theorem memLp_of_continuousOn_compact
    {F : Type*} [NormedAddCommGroup F]
    {region compact : Set SpatialPoint} (hregion : MeasurableSet region)
    (hcompact : IsCompact compact) (hsubset : region ⊆ compact)
    {function : SpatialPoint → F} (hcontinuous : ContinuousOn function compact)
    (p : ℝ≥0∞) : MemLp function p (volume.restrict region) := by
  let : IsFiniteMeasure (volume.restrict region) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hsubset).trans_lt hcompact.measure_lt_top⟩
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hcontinuous
  exact MemLp.of_bound ((hcontinuous.mono hsubset).aestronglyMeasurable hregion) bound
    ((ae_restrict_mem hregion).mono fun point hpoint => hbound point (hsubset hpoint))

theorem coordinate_quadratic_eq_inner
    (coefficient : CovariantTensor) (vector : SpatialPoint) :
    (∑ first : SpatialIndex, ∑ second : SpatialIndex,
      coefficient first second * vector first * vector second) =
      ⟪Elliptic.matrixCLM coefficient vector, vector⟫ := by
  rw [real_inner_comm, Elliptic.matrixCLM, Matrix.inner_toEuclideanCLM]
  change (∑ first : SpatialIndex, ∑ second : SpatialIndex,
    coefficient first second * vector first * vector second) =
      ∑ first, vector first * ∑ second, coefficient first second * vector second
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  ring

/-- Compact smooth coefficient data and a continuous vector with L2 weak
first derivatives give a genuine H1 regularized coordinate source. -/
theorem exists_coordinate_metric_source_weak_H1
    (region compact : Set SpatialPoint) (hregion : IsOpen region)
    (hcompact : IsCompact compact) (hsubset : region ⊆ compact)
    (coefficient : TensorField) (weight regularizer forcing : SpatialPoint → ℝ)
    (vector : SpatialPoint → SpatialPoint)
    (vectorDerivative : SpatialIndex → SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hcoefficient : ∀ point ∈ compact, ContDiffAt ℝ 1 coefficient point)
    (hweight : ∀ point ∈ compact, ContDiffAt ℝ 1 weight point)
    (hregularizer : ∀ point ∈ compact, ContDiffAt ℝ 1 regularizer point)
    (hforcing : ∀ point ∈ compact, ContDiffAt ℝ 1 forcing point)
    (hvector : ContinuousOn vector compact)
    (hvectorWeak : ∀ index, EllipticPdes.HasWeakFDerivOn ⟨region, hregion⟩
      (fun point => vector point index) (vectorDerivative index) volume)
    (hvectorL2 : ∀ index, MemLp (vectorDerivative index) 2 (volume.restrict region))
    (hcoercive : ∀ point ∈ compact, ∀ value : SpatialPoint,
      0 ≤ ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hregularizerNonzero : ∀ point ∈ compact, regularizer point ≠ 0)
    (scale : ℝ) (hscale : scale ≠ 0) :
    ∃ sourceDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ,
      EllipticPdes.HasWeakFDerivOn ⟨region, hregion⟩
        (fun point => weight point * RegularizedNorm.metricValue
          (Elliptic.matrixCLM (coefficient point)) (vector point)
          (scale * regularizer point) + scale * forcing point) sourceDerivative volume ∧
      MemLp (fun point => weight point * RegularizedNorm.metricValue
          (Elliptic.matrixCLM (coefficient point)) (vector point)
          (scale * regularizer point) + scale * forcing point) 2 (volume.restrict region) ∧
      MemLp sourceDerivative 2 (volume.restrict region) := by
  let : IsFiniteMeasure (volume.restrict region) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hsubset).trans_lt hcompact.measure_lt_top⟩
  let entry (first second : SpatialIndex) (point : SpatialPoint) :=
    coefficient point first second
  let vectorEntry (index : SpatialIndex) (point : SpatialPoint) := vector point index
  let scaledRegularizer (point : SpatialPoint) := scale * regularizer point
  let scaledForcing (point : SpatialPoint) := scale * forcing point
  have hentry (first second : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffAt ℝ 1 (entry first second) point :=
    (tensorEntryMap first second).contDiff.contDiffAt.comp point (hcoefficient point hp)
  have hscaledRegularizer (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffAt ℝ 1 scaledRegularizer point := contDiffAt_const.mul (hregularizer point hp)
  have hscaledForcing (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffAt ℝ 1 scaledForcing point := contDiffAt_const.mul (hforcing point hp)
  have hscalarWeak (function : SpatialPoint → ℝ)
      (hsmooth : ∀ point ∈ compact, ContDiffAt ℝ 1 function point) :
      EllipticPdes.HasWeakFDerivOn ⟨region, hregion⟩ function (fderiv ℝ function) volume :=
    EllipticPdes.hasWeakFDerivOn_fderiv
      (fun point hp => (hsmooth point (hsubset hp)).contDiffWithinAt)
  have hscalarDerivativeL2 (function : SpatialPoint → ℝ)
      (hsmooth : ∀ point ∈ compact, ContDiffAt ℝ 1 function point) :
      MemLp (fderiv ℝ function) 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact hregion.measurableSet hcompact hsubset
      (fun point hp => (hsmooth point hp).continuousAt_fderiv one_ne_zero |>.continuousWithinAt) 2
  have hentryBounds : ∀ first second, ∃ bound : ℝ,
      ∀ point ∈ compact, |entry first second point| ≤ bound := by
    intro first second
    simpa only [Real.norm_eq_abs] using hcompact.exists_bound_of_continuousOn
      (fun point hp => (hentry first second point hp).continuousAt.continuousWithinAt)
  choose entryBound hentryBound using hentryBounds
  have hvectorBounds : ∀ index, ∃ bound : ℝ,
      ∀ point ∈ compact, |vectorEntry index point| ≤ bound := by
    intro index
    have hcoordinate : ContinuousOn (vectorEntry index) compact :=
      (EuclideanSpace.proj index).continuous.comp_continuousOn hvector
    simpa only [Real.norm_eq_abs] using hcompact.exists_bound_of_continuousOn hcoordinate
  choose vectorBound hvectorBound using hvectorBounds
  obtain ⟨regularizerBound, hregularizerBound⟩ := hcompact.exists_bound_of_continuousOn
    (fun point hp => (hscaledRegularizer point hp).continuousAt.continuousWithinAt)
  obtain ⟨weightBound, hweightBound⟩ := hcompact.exists_bound_of_continuousOn
    (fun point hp => (hweight point hp).continuousAt.continuousWithinAt)
  obtain ⟨forcingBound, hforcingBound⟩ := hcompact.exists_bound_of_continuousOn
    (fun point hp => (hscaledForcing point hp).continuousAt.continuousWithinAt)
  let bound : ℝ := (∑ first : SpatialIndex, ∑ second : SpatialIndex, |entryBound first second|) +
    (∑ index : SpatialIndex, |vectorBound index|) + |regularizerBound| + |weightBound| + |forcingBound|
  have hbound : 0 ≤ bound := by dsimp only [bound]; positivity
  have hentrySumNonnegative : 0 ≤
      ∑ first : SpatialIndex, ∑ second : SpatialIndex, |entryBound first second| :=
    Finset.sum_nonneg (s := (Finset.univ : Finset SpatialIndex)) (fun first _ =>
      Finset.sum_nonneg (s := (Finset.univ : Finset SpatialIndex))
        (fun second _ => abs_nonneg (entryBound first second)))
  have hvectorSumNonnegative : 0 ≤ ∑ index : SpatialIndex, |vectorBound index| :=
    Finset.sum_nonneg (s := (Finset.univ : Finset SpatialIndex))
      (fun index _ => abs_nonneg (vectorBound index))
  have hentryLe (first second : SpatialIndex) : entryBound first second ≤ bound := by
    have hfirst : |entryBound first second| ≤ ∑ index : SpatialIndex, |entryBound first index| :=
      Finset.single_le_sum (s := (Finset.univ : Finset SpatialIndex))
        (fun index _ => abs_nonneg (entryBound first index)) (Finset.mem_univ second)
    have hsecond : (∑ next : SpatialIndex, |entryBound first next|) ≤
        ∑ index : SpatialIndex, ∑ next : SpatialIndex, |entryBound index next| :=
      Finset.single_le_sum (s := (Finset.univ : Finset SpatialIndex))
        (f := fun index => ∑ next : SpatialIndex, |entryBound index next|)
        (fun index _ => Finset.sum_nonneg
          (s := (Finset.univ : Finset SpatialIndex))
          (fun next _ => abs_nonneg (entryBound index next)))
        (Finset.mem_univ first)
    dsimp only [bound]
    nlinarith [le_abs_self (entryBound first second),
      hvectorSumNonnegative,
      abs_nonneg regularizerBound, abs_nonneg weightBound, abs_nonneg forcingBound]
  have hvectorLe (index : SpatialIndex) : vectorBound index ≤ bound := by
    have hsingle : |vectorBound index| ≤ ∑ next : SpatialIndex, |vectorBound next| :=
      Finset.single_le_sum (s := (Finset.univ : Finset SpatialIndex))
        (fun next _ => abs_nonneg (vectorBound next)) (Finset.mem_univ index)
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
    (fun point hp => (hscaledRegularizer point hp).continuousAt.continuousWithinAt.pow 2)
  obtain ⟨lower, hlower, hlowerBound⟩ := hcompact.exists_forall_le' hregularizerSquare
    (fun point hp => sq_pos_of_ne_zero (mul_ne_zero hscale (hregularizerNonzero point hp)))
  have hresult := exists_regularized_quadratic_source_weak_H1
    (Ω := ⟨region, hregion⟩) entry vectorEntry scaledRegularizer weight scaledForcing
    (fun first second => fderiv ℝ (entry first second)) vectorDerivative
    (fderiv ℝ scaledRegularizer) (fderiv ℝ weight) (fderiv ℝ scaledForcing)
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
        coefficient point first second * vector point first * vector point second) +
          scaledRegularizer point ^ 2
      rw [coordinate_quadratic_eq_inner]
      exact (hlowerBound point (hsubset hp)).trans
        (le_add_of_nonneg_left (hcoercive point (hsubset hp) (vector point))))
  simpa only [entry, vectorEntry, scaledRegularizer, scaledForcing,
    coordinate_quadratic_eq_inner, RegularizedNorm.metricValue, TopologicalSpace.Opens.coe_mk] using hresult

/-- This is the post-H2 handoff for an actual C1 scalar. The supplied
Hessian entries are weak derivatives of its actual first partials. -/
theorem exists_C1_scalar_source_weak_H1
    (region compact : Set SpatialPoint) (hregion : IsOpen region)
    (hcompact : IsCompact compact) (hsubset : region ⊆ compact)
    (coefficient : TensorField) (weight regularizer forcing function : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ compact, ContDiffAt ℝ 1 coefficient point)
    (hweight : ∀ point ∈ compact, ContDiffAt ℝ 1 weight point)
    (hregularizer : ∀ point ∈ compact, ContDiffAt ℝ 1 regularizer point)
    (hforcing : ∀ point ∈ compact, ContDiffAt ℝ 1 forcing point)
    (hfunction : ∀ point ∈ compact, ContDiffAt ℝ 1 function point)
    (hessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hhessian : ∀ first, HasWeakGradOn region (partialD first function) (hessian first))
    (hhessianL2 : ∀ first second, MemLp (hessian first second) 2 (volume.restrict region))
    (hcoercive : ∀ point ∈ compact, ∀ value : SpatialPoint,
      0 ≤ ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hregularizerNonzero : ∀ point ∈ compact, regularizer point ≠ 0)
    (scale : ℝ) (hscale : scale ≠ 0) :
    ∃ sourceDerivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ,
      EllipticPdes.HasWeakFDerivOn ⟨region, hregion⟩
        (RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function scale)
        sourceDerivative volume ∧
      MemLp (RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function scale)
        2 (volume.restrict region) ∧
      MemLp sourceDerivative 2 (volume.restrict region) := by
  have hgradient : ContinuousOn (gradient function) compact := by
    intro point hp
    change ContinuousWithinAt
      (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ function other)) compact point
    exact ((InnerProductSpace.toDual ℝ SpatialPoint).symm.toContinuousLinearEquiv.continuous.continuousAt.comp
      ((hfunction point hp).continuousAt_fderiv one_ne_zero)).continuousWithinAt
  have hpartialContinuous (index : SpatialIndex) : ContinuousOn (partialD index function) compact := by
    intro point hp
    exact (((hfunction point hp).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  have hpartialEq (index : SpatialIndex) : (fun point => gradient function point index) =
      partialD index function := by
    funext point
    exact gradient_coordinate_apply function point index
  have hgradientWeak (index : SpatialIndex) :
      EllipticPdes.HasWeakFDerivOn ⟨region, hregion⟩
        (fun point => gradient function point index) (gradCLM (hessian index)) volume := by
    rw [hpartialEq]
    apply (hasWeakGradOn_iff_hasWeakFDerivOn hregion
      ((hpartialContinuous index).mono hsubset |>.locallyIntegrableOn hregion.measurableSet)
      (fun second => locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hhessianL2 index second).locallyIntegrable (by norm_num)))).mp
    exact hhessian index
  exact exists_coordinate_metric_source_weak_H1 region compact hregion hcompact hsubset
    coefficient weight regularizer forcing (gradient function) (fun index => gradCLM (hessian index))
    hcoefficient hweight hregularizer hforcing hgradient hgradientWeak
    (fun index => (memLp_gradCLM_of_forall (by norm_num) (hhessianL2 index)).1)
    hcoercive hregularizerNonzero scale hscale

end JSPPenrose.WeakRegularizedSource
