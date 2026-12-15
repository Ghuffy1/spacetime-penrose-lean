module

public import JSPPenrose.ArtificialDirichletSourceH1
public import JSPPenrose.ArtificialDirichletH4
public import JSPPenrose.HalfBallSourceH2
public import JSPPenrose.HalfBallWeakH3C1
public import JSPPenrose.SourceH2Iterated

/-!
The one-sided H3 family supplies a C1 representative. The actual
regularized metric source then has one-sided H2, including an arbitrary
C2 vector shift. The signed reflected source is only differentiated in
tangential directions outside the upper half-ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection JSPPenrose.WeakRegularizedSource JSPPenrose.BoundaryH4

theorem metric_source_H2_of_C1_within_and_weak_H3
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (coefficient : TensorField) (weight regularizer forcing function : SpatialPoint → ℝ)
    (shift : SpatialPoint → SpatialPoint)
    (hcoefficient : ∀ point ∈ closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 coefficient (closedUpperHalfSpace 0) point)
    (hweight : ∀ point ∈ closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 weight (closedUpperHalfSpace 0) point)
    (hregularizer : ∀ point ∈ closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 regularizer (closedUpperHalfSpace 0) point)
    (hforcing : ∀ point ∈ closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 forcing (closedUpperHalfSpace 0) point)
    (hshift : ∀ point ∈ closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 shift (closedUpperHalfSpace 0) point)
    (hfunction : ∀ point ∈ closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 function (closedUpperHalfSpace 0) point)
    (hessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (third : SpatialIndex → SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hhessian : ∀ first, HasWeakGradOn (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius)
      (withinPartial 0 first function) (hessian first))
    (hthird : ∀ first second, HasWeakGradOn (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius)
      (hessian first second) (third first second))
    (hhessianL2 : ∀ first second, MemLp (hessian first second) 2
      (volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius)))
    (hthirdL2 : ∀ first second direction, MemLp (third first second direction) 2
      (volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius)))
    (hcoercive : ∀ point ∈ closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace 0,
      ∀ value : SpatialPoint, 0 ≤ ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hnonzero : ∀ point ∈ closedBall (0 : SpatialPoint) outerRadius ∩ closedUpperHalfSpace 0,
      regularizer point ≠ 0) :
    Nonempty (ScalarH2Data (openUpperHalfBall 0 (0 : SpatialPoint) radius)
      (isOpen_openUpperHalfBall 0 (0 : SpatialPoint) radius)
      (fun point => weight point * RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
        (gradientWithin function (closedUpperHalfSpace 0) point + shift point)
        (regularizer point) + forcing point)) := by
  classical
  let region := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) radius
  let upperSpace := closedUpperHalfSpace (0 : SpatialIndex)
  let compact := closedBall (0 : SpatialPoint) outerRadius ∩ upperSpace
  let entry := fun first second : SpatialIndex => fun point => coefficient point first second
  let vector := fun index : SpatialIndex => fun point => withinPartial 0 index function point + shift point index
  let radicand := fun point => (∑ first : SpatialIndex, ∑ second : SpatialIndex,
    entry first second point * vector first point * vector second point) + regularizer point ^ 2
  have hopen : IsOpen region := isOpen_openUpperHalfBall 0 0 radius
  have hcompact : IsCompact compact := (isCompact_closedBall (0 : SpatialPoint) outerRadius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hsubset : region ⊆ compact := by
    intro point hp
    refine ⟨ball_subset_closedBall (ball_subset_ball hradii.le hp.1), ?_⟩
    change (0 : ℝ) ≤ point (0 : SpatialIndex)
    exact (show (0 : ℝ) < point (0 : SpatialIndex) from hp.2).le
  have hclosedSubset : closedBall (0 : SpatialPoint) radius ∩ upperSpace ⊆ compact :=
    fun _ hp => ⟨closedBall_subset_closedBall hradii.le hp.1, hp.2⟩
  letI : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsubset).trans_lt hcompact.measure_lt_top⟩
  let functionData := fun index : SpatialIndex => Classical.choice
    (exists_scalarH2Data_of_withinPartial_with_weak_H3 0 (0 : SpatialPoint) (by simp)
      hradius hradii function hfunction hessian third hhessian hthird hhessianL2 hthirdL2 index)
  have hshiftEntry (index : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 2 (fun other => shift other index) upperSpace point := by
    change ContDiffWithinAt ℝ 2 ((EuclideanSpace.proj index : SpatialPoint →L[ℝ] ℝ) ∘ shift)
      upperSpace point
    exact (EuclideanSpace.proj index : SpatialPoint →L[ℝ] ℝ).contDiff.contDiffAt.comp_contDiffWithinAt
      point (hshift point hp)
  let shiftData := fun index : SpatialIndex => Classical.choice
    (exists_scalarH2Data_of_contDiffWithinAt_two_halfBall 0 (0 : SpatialPoint) radius
      (fun point => shift point index) (fun point hp => hshiftEntry index point (hclosedSubset hp)))
  let vectorData := fun index : SpatialIndex => (functionData index).add (shiftData index)
  let coefficientData := fun first second : SpatialIndex => Classical.choice
    (exists_scalarH2Data_of_contDiffWithinAt_two_halfBall 0 (0 : SpatialPoint) radius
      (entry first second) (fun point hp =>
        (tensorEntryMap first second).contDiff.contDiffAt.comp_contDiffWithinAt point
          (hcoefficient point (hclosedSubset hp))))
  obtain ⟨regularizerData⟩ := exists_scalarH2Data_of_contDiffWithinAt_two_halfBall 0 (0 : SpatialPoint) radius
    regularizer (fun point hp => hregularizer point (hclosedSubset hp))
  obtain ⟨weightData⟩ := exists_scalarH2Data_of_contDiffWithinAt_two_halfBall 0 (0 : SpatialPoint) radius
    weight (fun point hp => hweight point (hclosedSubset hp))
  obtain ⟨forcingData⟩ := exists_scalarH2Data_of_contDiffWithinAt_two_halfBall 0 (0 : SpatialPoint) radius
    forcing (fun point hp => hforcing point (hclosedSubset hp))
  have hgradient : ContinuousOn (gradientWithin function upperSpace) compact := by
    change ContinuousOn (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderivWithin ℝ function upperSpace point)) compact
    apply (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
    intro point hp
    exact ((hfunction point hp).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace 0) one_ne_zero hp.2).mono inter_subset_right
  have hvector : ContinuousOn (fun point => gradientWithin function upperSpace point + shift point) compact :=
    hgradient.add (fun point hp => (hshift point hp).continuousWithinAt.mono inter_subset_right)
  have hmatrix : ContinuousOn (fun point => Elliptic.matrixCLM (coefficient point)) compact :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn
      (fun point hp => (hcoefficient point hp).continuousWithinAt.mono inter_subset_right)
  have hradicand (point : SpatialPoint) : radicand point =
      ⟪Elliptic.matrixCLM (coefficient point) (gradientWithin function upperSpace point + shift point),
        gradientWithin function upperSpace point + shift point⟫ + regularizer point ^ 2 := by
    change (∑ first : SpatialIndex, ∑ second : SpatialIndex,
      coefficient point first second * (withinPartial 0 first function point + shift point first) *
        (withinPartial 0 second function point + shift point second)) + regularizer point ^ 2 = _
    simp_rw [← gradientWithin_coordinate_apply]
    exact congrArg (fun number : ℝ => number + regularizer point ^ 2)
      (coordinate_quadratic_eq_inner (coefficient point) (gradientWithin function upperSpace point + shift point))
  have hregularizerContinuous : ContinuousOn regularizer compact :=
    fun point hp => (hregularizer point hp).continuousWithinAt.mono inter_subset_right
  have hradicandContinuous : ContinuousOn radicand compact :=
    (((hmatrix.clm_apply hvector).inner hvector).add (hregularizerContinuous.pow 2)).congr
      (fun point _ => hradicand point)
  have hradicandPositive (point : SpatialPoint) (hp : point ∈ compact) : 0 < radicand point := by
    rw [hradicand]
    exact add_pos_of_nonneg_of_pos (hcoercive point hp _) (sq_pos_of_ne_zero (hnonzero point hp))
  obtain ⟨lower, hlower, hlowerBound⟩ := hcompact.exists_forall_le' hradicandContinuous hradicandPositive
  obtain ⟨upper, hupper⟩ := hcompact.exists_bound_of_continuousOn hradicandContinuous
  have hvalues : ∀ᵐ point ∂volume.restrict region, radicand point ∈ Icc lower upper := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with point hp
    exact ⟨hlowerBound point (hsubset hp),
      (le_abs_self _).trans (hupper point (hsubset hp))⟩
  have hdata := regularized_quadratic_source_H2 region hopen entry vector regularizer weight forcing
    coefficientData vectorData regularizerData weightData forcingData hlower hvalues
  refine ⟨ScalarH2Data.ofEq ?_ hdata⟩
  funext point
  change weight point * Real.sqrt (radicand point) + forcing point = _
  rw [hradicand]
  rfl

theorem exists_upper_source_H2_of_semilinear_H3
    {radius h3Radius outerRadius : ℝ} (hradius : 0 < radius)
    (hh3 : radius < h3Radius) (houter : h3Radius < outerRadius)
    (solution : H1amb (ball (0 : SpatialPoint) outerRadius))
    (source : L2D (ball (0 : SpatialPoint) outerRadius))
    (hsolution : solution ∈ W12 (ball (0 : SpatialPoint) outerRadius))
    (upperValue : L2D (openUpperHalfBall 0 (0 : SpatialPoint) h3Radius))
    (hregular : HasIteratedWeakDerivOn (openUpperHalfBall 0 (0 : SpatialPoint) h3Radius) 3 upperValue)
    (hvalue : (upperValue : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) h3Radius)] solution 0)
    (coefficient : TensorField) (weight regularizer forcing : SpatialPoint → ℝ)
    (shift : SpatialPoint → SpatialPoint)
    (hcoefficient : ∀ point ∈ closedBall (0 : SpatialPoint) h3Radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 coefficient (closedUpperHalfSpace 0) point)
    (hweight : ∀ point ∈ closedBall (0 : SpatialPoint) h3Radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 weight (closedUpperHalfSpace 0) point)
    (hregularizer : ∀ point ∈ closedBall (0 : SpatialPoint) h3Radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 regularizer (closedUpperHalfSpace 0) point)
    (hforcing : ∀ point ∈ closedBall (0 : SpatialPoint) h3Radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 forcing (closedUpperHalfSpace 0) point)
    (hshift : ∀ point ∈ closedBall (0 : SpatialPoint) h3Radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 shift (closedUpperHalfSpace 0) point)
    (hcoercive : ∀ point ∈ closedBall (0 : SpatialPoint) h3Radius ∩ closedUpperHalfSpace 0,
      ∀ vector : SpatialPoint, 0 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hnonzero : ∀ point ∈ closedBall (0 : SpatialPoint) h3Radius ∩ closedUpperHalfSpace 0,
      regularizer point ≠ 0)
    (hsource : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) outerRadius)]
      signedExtension 0 (-1) (fun point => weight point *
        RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
          (WithLp.toLp 2 (fun direction => solution direction.succ point) + shift point)
          (regularizer point) + forcing point)) :
    let upper := openUpperHalfBall 0 (0 : SpatialPoint) radius
    ∃ upperSource : L2D upper,
      Nonempty (HasIteratedWeakDerivOn upper 2 upperSource) ∧
      ((BoundaryHigherRegularity.restrictBall (0 : SpatialPoint) outerRadius radius source : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
          signedExtension 0 (-1) (extendL2 (isOpen_openUpperHalfBall 0 0 radius).measurableSet upperSource)) := by
  classical
  let bigUpper := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) h3Radius
  let repRadius := (radius + h3Radius) / 2
  let sourceRadius := (radius + repRadius) / 2
  let repUpper := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) repRadius
  let sourceUpper := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) sourceRadius
  let upper := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) radius
  have hradiusRep : radius < repRadius := by dsimp only [repRadius]; linarith
  have hrepBig : repRadius < h3Radius := by dsimp only [repRadius]; linarith
  have hradiusSource : radius < sourceRadius := by dsimp only [sourceRadius]; linarith
  have hsourceRep : sourceRadius < repRadius := by dsimp only [sourceRadius]; linarith
  have hsourceBig : sourceRadius < h3Radius := hsourceRep.trans hrepBig
  have hbigOuter : bigUpper ⊆ ball (0 : SpatialPoint) outerRadius :=
    inter_subset_left.trans (ball_subset_ball houter.le)
  let first := fun index : SpatialIndex => hregular.D [index]
  let second := fun index direction : SpatialIndex => hregular.D [direction, index]
  let third := fun index direction last : SpatialIndex => hregular.D [last, direction, index]
  have hfirst (index : SpatialIndex) : HasWeakDerivOn bigUpper index upperValue (first index) :=
    hregular.hasWeakDerivOn_D_singleton index
  have hsecond (index direction : SpatialIndex) : HasWeakDerivOn bigUpper direction
      (first index) (second index direction) := hregular.D_step direction [index] (by simp)
  have hthird (index direction last : SpatialIndex) : HasWeakDerivOn bigUpper last
      (second index direction) (third index direction last) :=
    hregular.D_step last [direction, index] (by simp)
  have hweak : HasWeakGradOn bigUpper upperValue (fun index => (first index : SpatialPoint → ℝ)) := by
    intro test htest hsupport htarget index
    exact hfirst index test htest hsupport htarget
  have hfirstWeak (index : SpatialIndex) : HasWeakGradOn bigUpper (first index)
      (fun direction => (second index direction : SpatialPoint → ℝ)) := by
    intro test htest hsupport htarget direction
    exact hsecond index direction test htest hsupport htarget
  have hsecondWeak (index direction : SpatialIndex) : HasWeakGradOn bigUpper (second index direction)
      (fun last => (third index direction last : SpatialPoint → ℝ)) := by
    intro test htest hsupport htarget last
    exact hthird index direction last test htest hsupport htarget
  obtain ⟨representative, _hC1Closed, hrepresentative, hpartials, hC1⟩ :=
    exists_C1_representative_of_halfBall_weakH3 0 (0 : SpatialPoint) (by simp)
      (hradius.trans hradiusRep) hrepBig upperValue
      (fun index => first index) (fun index direction => second index direction)
      (fun index direction last => third index direction last)
      hweak hfirstWeak hsecondWeak (Lp.memLp upperValue)
      (fun index => Lp.memLp (first index)) (fun index direction => Lp.memLp (second index direction))
      (fun index direction last => Lp.memLp (third index direction last))
  have hsourceUpperSubset : sourceUpper ⊆ bigUpper :=
    inter_subset_inter_left _ (ball_subset_ball hsourceBig.le)
  have hsourceRepSubset : sourceUpper ⊆ repUpper :=
    inter_subset_inter_left _ (ball_subset_ball hsourceRep.le)
  have hsourcePartials (index : SpatialIndex) : withinPartial 0 index representative
      =ᵐ[volume.restrict sourceUpper] (first index : SpatialPoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset hsourceRepSubset (hpartials index)
  have hsourceWeak (index : SpatialIndex) : HasWeakGradOn sourceUpper
      (withinPartial 0 index representative) (fun direction => (second index direction : SpatialPoint → ℝ)) :=
    ((hfirstWeak index).mono hsourceUpperSubset).congr_ae
      (Filter.EventuallyEq.symm (hsourcePartials index)) (fun _ => Filter.EventuallyEq.rfl)
  have hthirdWeak (index direction : SpatialIndex) : HasWeakGradOn sourceUpper
      (second index direction) (fun last => (third index direction last : SpatialPoint → ℝ)) :=
    (hsecondWeak index direction).mono hsourceUpperSubset
  have hclosedSource : closedBall (0 : SpatialPoint) sourceRadius ∩ closedUpperHalfSpace 0 ⊆
      closedBall (0 : SpatialPoint) h3Radius ∩ closedUpperHalfSpace 0 :=
    fun _ hp => ⟨closedBall_subset_closedBall hsourceBig.le hp.1, hp.2⟩
  obtain ⟨sourceData⟩ := metric_source_H2_of_C1_within_and_weak_H3 hradius hradiusSource
    coefficient weight regularizer forcing representative shift
    (fun point hp => hcoefficient point (hclosedSource hp))
    (fun point hp => hweight point (hclosedSource hp))
    (fun point hp => hregularizer point (hclosedSource hp))
    (fun point hp => hforcing point (hclosedSource hp))
    (fun point hp => hshift point (hclosedSource hp))
    (fun point hp => hC1 point ⟨closedBall_subset_ball hsourceRep hp.1, hp.2⟩)
    (fun index direction => second index direction) (fun index direction last => third index direction last)
    hsourceWeak hthirdWeak
    (fun index direction => (Lp.memLp (second index direction)).mono_measure
      (Measure.restrict_mono hsourceUpperSubset le_rfl))
    (fun index direction last => (Lp.memLp (third index direction last)).mono_measure
      (Measure.restrict_mono hsourceUpperSubset le_rfl))
    (fun point hp => hcoercive point (hclosedSource hp))
    (fun point hp => hnonzero point (hclosedSource hp))
  have hupperMeasurable : MeasurableSet upper := (isOpen_openUpperHalfBall 0 0 radius).measurableSet
  letI : IsFiniteMeasure (volume.restrict upper) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (inter_subset_left.trans ball_subset_closedBall :
      upper ⊆ closedBall (0 : SpatialPoint) radius)).trans_lt
      (isCompact_closedBall (0 : SpatialPoint) radius).measure_lt_top⟩
  let actualSource := fun point => weight point * RegularizedNorm.metricValue
    (Elliptic.matrixCLM (coefficient point))
      (gradientWithin representative (closedUpperHalfSpace 0) point + shift point)
      (regularizer point) + forcing point
  obtain ⟨hsourceL2, sourceFamily, _bound, _hbound, _hboundFamily⟩ :=
    exists_iterated_H2_of_scalarH2Data upper (isOpen_openUpperHalfBall 0 0 radius) actualSource sourceData
  let upperSource := hsourceL2.toLp actualSource
  have hgradientRep (index : SpatialIndex) : (solution index.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict bigUpper] first index :=
    derivative_class_eq_on_open_of_representations isOpen_ball.measurableSet
      (isOpen_openUpperHalfBall 0 0 h3Radius) hbigOuter index hvalue.symm
      (hasWeakDerivOn_of_mem_W12 hsolution index) (hfirst index)
  have hupperBig : upper ⊆ bigUpper := inter_subset_inter_left _ (ball_subset_ball hh3.le)
  have hupperRep : upper ⊆ repUpper := inter_subset_inter_left _ (ball_subset_ball hradiusRep.le)
  have hpartialsOriginal (index : SpatialIndex) : withinPartial 0 index representative
      =ᵐ[volume.restrict upper] solution index.succ :=
    Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset hupperRep (hpartials index))
      (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hupperBig (hgradientRep index)))
  let originalSource := fun point => weight point * RegularizedNorm.metricValue
    (Elliptic.matrixCLM (coefficient point))
      (WithLp.toLp 2 (fun direction => solution direction.succ point) + shift point)
      (regularizer point) + forcing point
  have hactualSource : originalSource =ᵐ[volume.restrict upper]
      (extendL2 hupperMeasurable upperSource : SpatialPoint → ℝ) := by
    filter_upwards [Filter.eventually_all.mpr hpartialsOriginal, hsourceL2.coeFn_toLp,
      ae_restrict_of_ae (coeFn_extendL2 hupperMeasurable upperSource), ae_restrict_mem hupperMeasurable]
      with point hpartial hclass hextend hp
    rw [hextend, indicator_of_mem hp, hclass]
    have hvector : gradientWithin representative (closedUpperHalfSpace 0) point =
        WithLp.toLp 2 (fun direction => solution direction.succ point) := by
      apply PiLp.ext
      intro direction
      simpa only [gradientWithin_coordinate_apply, PiLp.toLp_apply] using hpartial direction
    change originalSource point = weight point * RegularizedNorm.metricValue
      (Elliptic.matrixCLM (coefficient point))
      (gradientWithin representative (closedUpperHalfSpace 0) point + shift point)
      (regularizer point) + forcing point
    rw [hvector]
  refine ⟨upperSource, ⟨sourceFamily⟩, ?_⟩
  have hsourceRestricted : (source : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)] signedExtension 0 (-1) originalSource :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (hh3.trans houter).le) hsource
  exact Filter.EventuallyEq.trans
    (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
      (ball_subset_ball (hh3.trans houter).le) source)
    (Filter.EventuallyEq.trans hsourceRestricted
      (signedExtension_congr_on_upper_halfBall 0 (-1) radius hactualSource))

theorem exists_upper_source_H2_of_odd_semilinear_solution
    {radius h3Radius middleRadius sourceRadius outerRadius : ℝ} (hradius : 0 < radius)
    (hh3 : radius < h3Radius) (hmiddle : h3Radius < middleRadius)
    (hsourceRadius : middleRadius < sourceRadius) (houter : sourceRadius < outerRadius)
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (coefficients : JSPPenrose.BoundaryH3.BoundaryThirdDerivativeCoefficients operator
      (0 : SpatialPoint) h3Radius middleRadius)
    (solution : H1amb (ball (0 : SpatialPoint) outerRadius))
    (source : L2D (ball (0 : SpatialPoint) outerRadius))
    (hsolution : IsLocalWeakSolution operator (ball (0 : SpatialPoint) outerRadius) solution source)
    (coefficient : TensorField) (weight regularizer forcing : SpatialPoint → ℝ)
    (shift : SpatialPoint → SpatialPoint)
    (hcoefficient : ∀ point ∈ closedBall (0 : SpatialPoint) sourceRadius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 coefficient (closedUpperHalfSpace 0) point)
    (hweight : ∀ point ∈ closedBall (0 : SpatialPoint) sourceRadius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 weight (closedUpperHalfSpace 0) point)
    (hregularizer : ∀ point ∈ closedBall (0 : SpatialPoint) sourceRadius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 regularizer (closedUpperHalfSpace 0) point)
    (hforcing : ∀ point ∈ closedBall (0 : SpatialPoint) sourceRadius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 forcing (closedUpperHalfSpace 0) point)
    (hshift : ∀ point ∈ closedBall (0 : SpatialPoint) sourceRadius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 2 shift (closedUpperHalfSpace 0) point)
    (hsymmetric : ∀ point ∈ closedBall (0 : SpatialPoint) sourceRadius ∩ closedUpperHalfSpace 0,
      (Elliptic.matrixCLM (coefficient point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ closedBall (0 : SpatialPoint) sourceRadius ∩ closedUpperHalfSpace 0,
      ∀ vector : SpatialPoint, vector ≠ 0 → 0 < ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hnonzero : ∀ point ∈ closedBall (0 : SpatialPoint) sourceRadius ∩ closedUpperHalfSpace 0,
      regularizer point ≠ 0)
    (hsource : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) outerRadius)]
      signedExtension 0 (-1) (fun point => weight point *
        RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
          (WithLp.toLp 2 (fun direction => solution direction.succ point) + shift point)
          (regularizer point) + forcing point)) :
    let upper := openUpperHalfBall 0 (0 : SpatialPoint) radius
    ∃ upperSource : L2D upper,
      Nonempty (HasIteratedWeakDerivOn upper 2 upperSource) ∧
      ((BoundaryHigherRegularity.restrictBall (0 : SpatialPoint) outerRadius radius source : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
          signedExtension 0 (-1) (extendL2 (isOpen_openUpperHalfBall 0 0 radius).measurableSet upperSource)) := by
  obtain ⟨upperValue, ⟨h3⟩, hvalue⟩ := exists_upper_H3_of_odd_semilinear_solution
    (hradius.trans hh3) hmiddle hsourceRadius houter operator hoperator htransport hzeroth coefficients
      solution source hsolution coefficient weight regularizer forcing shift
      (fun point hp => (hcoefficient point hp).of_le (by norm_num))
      (fun point hp => (hweight point hp).of_le (by norm_num))
      (fun point hp => (hregularizer point hp).of_le (by norm_num))
      (fun point hp => (hforcing point hp).of_le (by norm_num))
      (fun point hp => (hshift point hp).of_le (by norm_num)) hsymmetric hpositive hnonzero hsource
  have hclosedSubset : closedBall (0 : SpatialPoint) h3Radius ∩ closedUpperHalfSpace 0 ⊆
      closedBall (0 : SpatialPoint) sourceRadius ∩ closedUpperHalfSpace 0 :=
    fun _ hp => ⟨closedBall_subset_closedBall (hmiddle.trans hsourceRadius).le hp.1, hp.2⟩
  apply exists_upper_source_H2_of_semilinear_H3 hradius hh3 ((hmiddle.trans hsourceRadius).trans houter)
    solution source hsolution.1 upperValue h3 hvalue coefficient weight regularizer forcing shift
    (fun point hp => hcoefficient point (hclosedSubset hp))
    (fun point hp => hweight point (hclosedSubset hp))
    (fun point hp => hregularizer point (hclosedSubset hp))
    (fun point hp => hforcing point (hclosedSubset hp))
    (fun point hp => hshift point (hclosedSubset hp))
    _ (fun point hp => hnonzero point (hclosedSubset hp)) hsource
  intro point hp vector
  by_cases hzero : vector = 0
  · simp [hzero]
  · exact le_of_lt (hpositive point (hclosedSubset hp) vector hzero)

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
