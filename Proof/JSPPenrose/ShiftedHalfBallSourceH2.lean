module

public import JSPPenrose.HalfBallSourceH2
public import JSPPenrose.ShiftedScalarSourceH1

/-!
The regularized source for the homogeneous-Neumann unknown w is evaluated
at w + scale * lift. The source H2 construction below keeps that shift in
the gradient. The fixed lift needs C3 from the upper side, and w needs C1
from the upper side together with genuine weak H3 fields.

The forcing input includes any fixed Laplacian-of-lift correction required
by the transformed equation. The conclusion concerns each fixed nonzero
scale and asserts no estimate uniform as the scale tends to zero.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.WeakRegularizedSource

open EllipticPdes.Sobolev EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

theorem withinPartial_affine_lift
    (normal direction : SpatialIndex) (function lift : SpatialPoint → ℝ) (scale : ℝ)
    {point : SpatialPoint} (hpoint : point ∈ closedUpperHalfSpace normal)
    (hfunction : ContDiffWithinAt ℝ 1 function (closedUpperHalfSpace normal) point)
    (hlift : ContDiffWithinAt ℝ 1 lift (closedUpperHalfSpace normal) point) :
    withinPartial normal direction (fun other => function other + scale * lift other) point =
      withinPartial normal direction function point + scale * withinPartial normal direction lift point := by
  have hunique := uniqueDiffOn_closedUpperHalfSpace normal point hpoint
  unfold withinPartial
  rw [fderivWithin_fun_add hunique (hfunction.differentiableWithinAt one_ne_zero)
      ((hlift.differentiableWithinAt one_ne_zero).const_mul scale),
    fderivWithin_const_mul hunique (hlift.differentiableWithinAt one_ne_zero) scale]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]

theorem shifted_coordinate_source_H2_of_C1Within_and_weak_H3
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (coefficient : TensorField) (weight regularizer forcing lift function : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 coefficient (closedUpperHalfSpace normal) point)
    (hweight : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 weight (closedUpperHalfSpace normal) point)
    (hregularizer : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 regularizer (closedUpperHalfSpace normal) point)
    (hforcing : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 forcing (closedUpperHalfSpace normal) point)
    (hlift : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 3 lift (closedUpperHalfSpace normal) point)
    (hfunction : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 function (closedUpperHalfSpace normal) point)
    (hessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (third : SpatialIndex → SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hhessian : ∀ first, HasWeakGradOn (openUpperHalfBall normal base outerRadius)
      (withinPartial normal first function) (hessian first))
    (hthird : ∀ first second, HasWeakGradOn (openUpperHalfBall normal base outerRadius)
      (hessian first second) (third first second))
    (hhessianL2 : ∀ first second, MemLp (hessian first second) 2
      (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (hthirdL2 : ∀ first second direction, MemLp (third first second direction) 2
      (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (hcoercive : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ∀ value : SpatialPoint, 0 ≤ ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      regularizer point ≠ 0)
    (scale : ℝ) (hscale : scale ≠ 0) :
    Nonempty (ScalarH2Data (openUpperHalfBall normal base radius)
      (isOpen_openUpperHalfBall normal base radius)
      (RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace normal)
        coefficient weight regularizer forcing lift function scale)) := by
  let region := openUpperHalfBall normal base radius
  let compact := closedBall base outerRadius ∩ closedUpperHalfSpace normal
  let shifted := fun point => function point + scale * lift point
  let entry (first second : SpatialIndex) (point : SpatialPoint) := coefficient point first second
  let vector (index : SpatialIndex) := withinPartial normal index shifted
  let scaledRegularizer (point : SpatialPoint) := scale * regularizer point
  let scaledForcing (point : SpatialPoint) := scale * forcing point
  let radicand (point : SpatialPoint) :=
    (∑ first : SpatialIndex, ∑ second : SpatialIndex,
      entry first second point * vector first point * vector second point) + scaledRegularizer point ^ 2
  have hopen : IsOpen region := isOpen_openUpperHalfBall normal base radius
  have hcompact : IsCompact compact := (isCompact_closedBall base outerRadius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have hsubset : region ⊆ compact := by
    intro point hp
    refine ⟨ball_subset_closedBall (ball_subset_ball hradii.le hp.1), ?_⟩
    change 0 ≤ point normal
    exact (show 0 < point normal from hp.2).le
  have hcompactSubset : closedBall base radius ∩ closedUpperHalfSpace normal ⊆ compact :=
    fun _ hp => ⟨closedBall_subset_closedBall hradii.le hp.1, hp.2⟩
  let : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsubset).trans_lt hcompact.measure_lt_top⟩
  have hentry (first second : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 2 (entry first second) (closedUpperHalfSpace normal) point :=
    (tensorEntryMap first second).contDiff.contDiffAt.comp_contDiffWithinAt point (hcoefficient point hp)
  have hliftPartial (index : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 2 (withinPartial normal index lift) (closedUpperHalfSpace normal) point :=
    ((hlift point hp).fderivWithin_right (uniqueDiffOn_closedUpperHalfSpace normal)
      (by norm_num) hp.2).clm_apply contDiffWithinAt_const
  let functionData (index : SpatialIndex) :
      ScalarH2Data region hopen (withinPartial normal index function) :=
    Classical.choice (exists_scalarH2Data_of_withinPartial_with_weak_H3 normal base hbase hradius hradii
      function hfunction hessian third hhessian hthird hhessianL2 hthirdL2 index)
  let liftData (index : SpatialIndex) :
      ScalarH2Data region hopen (withinPartial normal index lift) :=
    Classical.choice (exists_scalarH2Data_of_contDiffWithinAt_two_halfBall normal base radius
      (withinPartial normal index lift) (fun point hp => hliftPartial index point (hcompactSubset hp)))
  have hvectorEq (index : SpatialIndex) : vector index =ᵐ[volume.restrict region]
      (fun point => withinPartial normal index function point +
        scale * withinPartial normal index lift point) := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with point hp
    exact withinPartial_affine_lift normal index function lift scale (hsubset hp).2
      (hfunction point (hsubset hp)) ((hlift point (hsubset hp)).of_le (by norm_num))
  let vectorData (index : SpatialIndex) : ScalarH2Data region hopen (vector index) := {
    derivative := ((functionData index).add ((ScalarH2Data.const scale).mul (liftData index))).derivative
    secondDerivative := ((functionData index).add ((ScalarH2Data.const scale).mul (liftData index))).secondDerivative
    value_top := ((functionData index).add ((ScalarH2Data.const scale).mul (liftData index))).value_top.ae_eq
      (hvectorEq index).symm
    weak_derivative :=
      ((functionData index).add ((ScalarH2Data.const scale).mul (liftData index))).weak_derivative.congr_ae
        (hvectorEq index).symm Filter.EventuallyEq.rfl
    derivative_six := ((functionData index).add ((ScalarH2Data.const scale).mul (liftData index))).derivative_six
    weak_second := ((functionData index).add ((ScalarH2Data.const scale).mul (liftData index))).weak_second
    second_two := ((functionData index).add ((ScalarH2Data.const scale).mul (liftData index))).second_two
  }
  let coefficientData (first second : SpatialIndex) : ScalarH2Data region hopen (entry first second) :=
    Classical.choice (exists_scalarH2Data_of_contDiffWithinAt_two_halfBall normal base radius
      (entry first second) (fun point hp => hentry first second point (hcompactSubset hp)))
  have hscaledRegularizer (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 2 scaledRegularizer (closedUpperHalfSpace normal) point :=
    contDiffWithinAt_const.mul (hregularizer point hp)
  have hscaledForcing (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 2 scaledForcing (closedUpperHalfSpace normal) point :=
    contDiffWithinAt_const.mul (hforcing point hp)
  obtain ⟨regularizerData⟩ := exists_scalarH2Data_of_contDiffWithinAt_two_halfBall normal base radius
    scaledRegularizer (fun point hp => hscaledRegularizer point (hcompactSubset hp))
  obtain ⟨weightData⟩ := exists_scalarH2Data_of_contDiffWithinAt_two_halfBall normal base radius
    weight (fun point hp => hweight point (hcompactSubset hp))
  obtain ⟨forcingData⟩ := exists_scalarH2Data_of_contDiffWithinAt_two_halfBall normal base radius
    scaledForcing (fun point hp => hscaledForcing point (hcompactSubset hp))
  have hshifted (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 1 shifted (closedUpperHalfSpace normal) point :=
    (hfunction point hp).add (contDiffWithinAt_const.mul ((hlift point hp).of_le (by norm_num)))
  have hgradient : ContinuousOn (gradientWithin shifted (closedUpperHalfSpace normal)) compact := by
    change ContinuousOn (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderivWithin ℝ shifted (closedUpperHalfSpace normal) point)) compact
    apply (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
    intro point hp
    exact ((hshifted point hp).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace normal) one_ne_zero hp.2).mono inter_subset_right
  have hoperator : ContinuousOn (fun point => Elliptic.matrixCLM (coefficient point)) compact :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn
      (fun point hp => (hcoefficient point hp).continuousWithinAt.mono inter_subset_right)
  have hradicandEq (point : SpatialPoint) : radicand point =
      ⟪Elliptic.matrixCLM (coefficient point) (gradientWithin shifted (closedUpperHalfSpace normal) point),
        gradientWithin shifted (closedUpperHalfSpace normal) point⟫ + scaledRegularizer point ^ 2 := by
    simp only [radicand, entry, vector]
    simp_rw [← gradientWithin_coordinate_apply]
    rw [coordinate_quadratic_eq_inner]
  have hradicandContinuous : ContinuousOn radicand compact := by
    have hregularizerContinuous : ContinuousOn scaledRegularizer compact :=
      fun point hp => (hscaledRegularizer point hp).continuousWithinAt.mono inter_subset_right
    exact (((hoperator.clm_apply hgradient).inner hgradient).add
      (hregularizerContinuous.pow 2)).congr (fun point _ => hradicandEq point)
  have hradicandPositive (point : SpatialPoint) (hp : point ∈ compact) : 0 < radicand point := by
    rw [hradicandEq]
    exact add_pos_of_nonneg_of_pos (hcoercive point hp _) (sq_pos_of_ne_zero
      (mul_ne_zero hscale (hregularizerNonzero point hp)))
  obtain ⟨lower, hlower, hlowerBound⟩ := hcompact.exists_forall_le' hradicandContinuous hradicandPositive
  obtain ⟨upper, hupper⟩ := hcompact.exists_bound_of_continuousOn hradicandContinuous
  have hvalues : ∀ᵐ point ∂volume.restrict region, radicand point ∈ Icc lower upper := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with point hp
    exact ⟨hlowerBound point (hsubset hp),
      (le_abs_self (radicand point)).trans (hupper point (hsubset hp))⟩
  have hresult := regularized_quadratic_source_H2 region hopen entry vector
    scaledRegularizer weight scaledForcing coefficientData vectorData regularizerData weightData forcingData
    hlower hvalues
  refine ⟨ScalarH2Data.ofEq ?_ hresult⟩
  funext point
  change weight point * Real.sqrt (radicand point) + scaledForcing point = _
  rw [hradicandEq]
  rfl

end JSPPenrose.WeakRegularizedSource
