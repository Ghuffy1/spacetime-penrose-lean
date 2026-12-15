module

public import JSPPenrose.HalfBallUnboundedMetricWeakSource
public import JSPPenrose.BoundaryThirdDerivatives
public import JSPPenrose.BoundaryThirdDerivativeCoefficients
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
A reflected H1 weak solution of the shifted metric equation has genuine
upper-half-ball derivatives through order three. The Lipschitz linear H2
estimate first supplies derivatives of its weak gradient. The unbounded
vector source chain rule then supplies H1 regularity of its actual source,
which permits the existing tangential and normal third-derivative recovery.

The fixed shift can be a scaled gradient of a smooth Neumann lift. Its
first derivatives and the fixed coefficient bounds are obtained from
one-sided C1 regularity on the compact outer upper half-ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.WeakRegularizedSource

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open BoundaryH3 NeumannReflection

theorem exists_upper_third_derivatives_of_regularized_H1_solution
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (base : SpatialPoint) (hbase : base 0 = 0)
    {radius middleRadius sourceRadius h2Radius outerRadius : ℝ}
    (hradius : 0 < radius) (hinner : radius < middleRadius)
    (hmiddle : middleRadius < sourceRadius) (hsourceRadius : sourceRadius < h2Radius)
    (houter : h2Radius < outerRadius)
    (coefficients : BoundaryThirdDerivativeCoefficients operator base radius middleRadius)
    (coefficient : TensorField) (weight regularizer forcing : SpatialPoint → ℝ)
    (shift : SpatialPoint → SpatialPoint)
    (hcoefficient : ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 coefficient (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hweight : ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 weight (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hregularizer : ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 regularizer (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hforcing : ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 forcing (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hshift : ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 shift (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hsymmetric : ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      (Elliptic.matrixCLM (coefficient point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ∀ vector : SpatialPoint, vector ≠ 0 → 0 < ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      regularizer point ≠ 0)
    (function source : L2D (ball base outerRadius))
    (gradient : SpatialIndex → L2D (ball base outerRadius))
    (hgradient : ∀ index, HasWeakDerivOn (ball base outerRadius) index function (gradient index))
    (hsource : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base outerRadius)]
      evenExtension 0 (fun point => weight point * RegularizedNorm.metricValue
        (Elliptic.matrixCLM (coefficient point))
        (WithLp.toLp 2 (fun index => gradient index point) + shift point)
        (regularizer point) + forcing point))
    (hsolution : LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
      source function (fun index => gradient index)) :
    ∃ hessian : SpatialIndex → SpatialIndex → L2D (openUpperHalfBall 0 base radius),
      ∃ third : SpatialIndex → SpatialIndex → SpatialIndex → L2D (openUpperHalfBall 0 base radius),
        (∀ second, HasWeakGradOn (openUpperHalfBall 0 base radius) (gradient second)
          (fun first => (hessian first second : SpatialPoint → ℝ))) ∧
        (∀ first second, HasWeakGradOn (openUpperHalfBall 0 base radius) (hessian first second)
          (fun direction => (third first second direction : SpatialPoint → ℝ))) := by
  classical
  let outer := ball base outerRadius
  let h2Compact := closedBall base h2Radius
  let h2Upper := openUpperHalfBall 0 base h2Radius
  let compact := h2Compact ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let upperSpace := closedUpperHalfSpace (0 : SpatialIndex)
  let sourceBall := ball base sourceRadius
  let upper := openUpperHalfBall 0 base radius
  have hsourcePositive : 0 < sourceRadius := (hradius.trans hinner).trans hmiddle
  have h2CompactOuter : h2Compact ⊆ outer := closedBall_subset_ball houter
  have h2UpperOuter : h2Upper ⊆ outer :=
    inter_subset_left.trans (ball_subset_ball houter.le)
  have h2UpperCompact : h2Upper ⊆ h2Compact := inter_subset_left.trans ball_subset_closedBall
  have h2UpperClosed : h2Upper ⊆ compact := by
    intro point hp
    refine ⟨h2UpperCompact hp, ?_⟩
    change 0 ≤ point 0
    exact (show 0 < point 0 from hp.2).le
  have hcompact : IsCompact compact := (isCompact_closedBall base h2Radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hopen : IsOpen h2Upper := isOpen_openUpperHalfBall 0 base h2Radius
  let : IsFiniteMeasure (volume.restrict h2Upper) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono h2UpperClosed).trans_lt hcompact.measure_lt_top⟩
  let U : H1amb outer := WithLp.toLp 2 (Fin.cons function gradient)
  have hgradientWeak : HasWeakGradOn outer function (fun index => gradient index) := by
    intro test htest hsupport hsubset index
    exact hgradient index test htest hsupport hsubset
  have hsame (value : L2D outer) : (Lp.memLp value).toLp value = value :=
    Lp.ext (Lp.memLp value).coeFn_toLp
  have hlocal : IsLocalWeakSolution operator outer U source := by
    have hpackage := isLocalWeakSolution_of_localWeakSol operator (Lp.memLp function)
      (fun index => Lp.memLp (gradient index)) (Lp.memLp source) hgradientWeak hsolution
    simpa only [hsame] using hpackage
  obtain ⟨_h2Constant, _h2Nonnegative, h2Estimate⟩ :=
    interior_H2_estimate_W12_of_isLipCoeff (n := 2) operator isOpen_ball hoperator
      (isCompact_closedBall base h2Radius) h2CompactOuter
  have h2 (first second : SpatialIndex) : ∃ value : L2D h2Compact,
      HasWeakDerivOn h2Compact first
        (restrictL2 (Ω := h2Compact) (extendL2 isOpen_ball.measurableSet (gradient second))) value := by
    obtain ⟨value, hweak, _hnorm⟩ := h2Estimate U source hlocal first second
    refine ⟨value, ?_⟩
    have hcomponent : U second.succ = gradient second := rfl
    simpa only [hcomponent] using hweak
  choose hessianCompact hhessianCompact using h2
  let hessianUpper (first second : SpatialIndex) : L2D h2Upper :=
    restrictL2 (Ω := h2Upper) (extendL2 isClosed_closedBall.measurableSet (hessianCompact first second))
  have hgradientRep (index : SpatialIndex) :
      (restrictL2 (Ω := h2Compact) (extendL2 isOpen_ball.measurableSet (gradient index))
        : SpatialPoint → ℝ) =ᵐ[volume.restrict h2Upper] gradient index :=
    ae_restrict_of_ae_restrict_of_subset h2UpperCompact
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isClosed_closedBall.measurableSet
        h2CompactOuter (gradient index))
  have hhessianUpper (second : SpatialIndex) : HasWeakGradOn h2Upper (gradient second)
      (fun first => (hessianUpper first second : SpatialPoint → ℝ)) := by
    intro test htest hsupport hsubset first
    have hweak := weakDerivativeOn_restrict_of_ae_eq h2UpperCompact first
      (hgradientRep second) (hhessianCompact first second)
    have hrep := coeFn_restrictL2_extendL2_of_subset isClosed_closedBall.measurableSet
      hopen.measurableSet h2UpperCompact (hessianCompact first second)
    have hequal : (∫ point in h2Upper, hessianUpper first second point * test point) =
        ∫ point in h2Upper, hessianCompact first second point * test point := by
      apply integral_congr_ae
      filter_upwards [hrep] with point hp
      rw [hp]
    change (∫ point in h2Upper, gradient second point * partialD first test point) =
      -(∫ point in h2Upper, hessianUpper first second point * test point)
    rw [hequal]
    exact hweak test htest hsupport hsubset
  have hgradientMem (index : SpatialIndex) : MemLp (gradient index) 2 (volume.restrict h2Upper) :=
    (Lp.memLp (gradient index)).mono_measure (Measure.restrict_mono h2UpperOuter le_rfl)
  have hgradientFrechet (index : SpatialIndex) : EllipticPdes.HasWeakFDerivOn ⟨h2Upper, hopen⟩
      (gradient index) (gradCLM (fun direction => hessianUpper direction index)) volume :=
    (hasWeakGradOn_iff_hasWeakFDerivOn hopen
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hgradientMem index).integrable (by norm_num)).locallyIntegrable)
      (fun direction => locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp (hessianUpper direction index)).integrable (by norm_num)).locallyIntegrable)).mp
      (hhessianUpper index)
  have hshiftEntry (index : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 1 (fun other => shift other index) upperSpace point := by
    change ContDiffWithinAt ℝ 1
      ((EuclideanSpace.proj index : SpatialPoint →L[ℝ] ℝ) ∘ shift)
      (closedUpperHalfSpace (0 : SpatialIndex)) point
    exact (EuclideanSpace.proj index : SpatialPoint →L[ℝ] ℝ).contDiff.contDiffAt.comp_contDiffWithinAt
      point (hshift point hp)
  have hshiftWeak (index : SpatialIndex) : EllipticPdes.HasWeakFDerivOn ⟨h2Upper, hopen⟩
      (fun point => shift point index) (fderivWithin ℝ (fun point => shift point index) upperSpace) volume := by
    have hclassical : ContDiffOn ℝ 1 (fun point => shift point index) h2Upper := by
      intro point hp
      exact ((hshiftEntry index point (h2UpperClosed hp)).contDiffAt
        (closedUpperHalfSpace_mem_nhds 0 (show 0 < point 0 from hp.2))).contDiffWithinAt
    apply (EllipticPdes.hasWeakFDerivOn_fderiv hclassical).congr_ae Filter.EventuallyEq.rfl
    filter_upwards [ae_restrict_mem hopen.measurableSet] with point hp
    exact (fderivWithin_of_mem_nhds
      (closedUpperHalfSpace_mem_nhds 0 (show 0 < point 0 from hp.2))).symm
  have hshiftMem (index : SpatialIndex) : MemLp (fun point => shift point index) 2 (volume.restrict h2Upper) :=
    memLp_of_continuousOn_compact hopen.measurableSet hcompact h2UpperClosed
      (fun point hp => (hshiftEntry index point hp).continuousWithinAt.mono inter_subset_right) 2
  have hshiftDerivativeMem (index : SpatialIndex) :
      MemLp (fderivWithin ℝ (fun point => shift point index) upperSpace) 2 (volume.restrict h2Upper) :=
    memLp_of_continuousOn_compact hopen.measurableSet hcompact h2UpperClosed
      (fun point hp => ((hshiftEntry index point hp).continuousWithinAt_fderivWithin
        (uniqueDiffOn_closedUpperHalfSpace 0) one_ne_zero hp.2).mono inter_subset_right) 2
  let vector := fun point => WithLp.toLp 2 (fun index => gradient index point) + shift point
  let vectorDerivative := fun index point => gradCLM (fun direction => hessianUpper direction index) point +
    fderivWithin ℝ (fun other => shift other index) upperSpace point
  have hvector : MemLp vector 2 (volume.restrict h2Upper) := by
    apply memLp_piLp_iff.mpr
    intro index
    exact (hgradientMem index).add (hshiftMem index)
  have hvectorWeak (index : SpatialIndex) : EllipticPdes.HasWeakFDerivOn ⟨h2Upper, hopen⟩
      (fun point => vector point index) (vectorDerivative index) volume := by
    have h := (hgradientFrechet index).add (hshiftWeak index)
    exact h.congr_ae (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hvectorDerivative (index : SpatialIndex) : MemLp (vectorDerivative index) 2 (volume.restrict h2Upper) :=
    ((memLp_gradCLM_of_forall (by norm_num) (fun direction => Lp.memLp (hessianUpper direction index))).1).add
      (hshiftDerivativeMem index)
  obtain ⟨sourceGradient, hsourceGradientWeak, hsourceMem, hsourceGradientMem⟩ :=
    exists_reflected_halfBall_unbounded_metric_source_weak_H1 base hbase hsourcePositive hsourceRadius
      coefficient weight regularizer forcing vector vectorDerivative hcoefficient hweight hregularizer
      hforcing hvector hvectorWeak hvectorDerivative hsymmetric hpositive hregularizerNonzero
  let actualSource := evenExtension 0 (fun point => weight point * RegularizedNorm.metricValue
    (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point) + forcing point)
  have hsourceOuter : sourceBall ⊆ outer := ball_subset_ball (hsourceRadius.trans houter).le
  let restrictSource (value : L2D outer) : L2D sourceBall :=
    restrictL2 (Ω := sourceBall) (extendL2 isOpen_ball.measurableSet value)
  have hrestrictSource (value : L2D outer) :
      (restrictSource value : SpatialPoint → ℝ) =ᵐ[volume.restrict sourceBall] value :=
    coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet hsourceOuter value
  let localSource := hsourceMem.toLp actualSource
  let localSourceGradient (index : SpatialIndex) := (hsourceGradientMem index).toLp (sourceGradient index)
  have hsourceRep : (restrictSource source : SpatialPoint → ℝ) =ᵐ[volume.restrict sourceBall] actualSource :=
    (hrestrictSource source).trans (ae_restrict_of_ae_restrict_of_subset hsourceOuter hsource)
  have hlocalSource : localSource = restrictSource source :=
    Lp.ext (hsourceMem.coeFn_toLp.trans hsourceRep.symm)
  have hlocalGradient (index : SpatialIndex) : HasWeakDerivOn sourceBall index
      (restrictSource function) (restrictSource (gradient index)) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet hsourceOuter
      index (hgradient index)
  have hlocalSourceGradient (index : SpatialIndex) : HasWeakDerivOn sourceBall index
      localSource (localSourceGradient index) :=
    hasWeakDerivOn_of_hasWeakGradOn_toLp hsourceMem hsourceGradientMem hsourceGradientWeak index
  have hlocalSolution : LocalWeakSol sourceBall operator.a operator.b operator.c localSource
      (restrictSource function) (fun index => restrictSource (gradient index)) := by
    rw [hlocalSource]
    exact localWeakSol_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet hsourceOuter
      operator function source gradient hsolution
  let bound := ‖localSource‖ + ‖restrictSource function‖ +
    (∑ index : SpatialIndex, ‖restrictSource (gradient index)‖) +
      ∑ index : SpatialIndex, ‖localSourceGradient index‖
  have hbound : 0 ≤ bound := by dsimp only [bound]; positivity
  have hgradientSum : 0 ≤ ∑ index : SpatialIndex, ‖restrictSource (gradient index)‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hsourceGradientSum : 0 ≤ ∑ index : SpatialIndex, ‖localSourceGradient index‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hvalueBound : ‖localSource‖ + ‖restrictSource function‖ ≤ bound := by dsimp only [bound]; linarith
  have hgradientBound (index : SpatialIndex) : ‖restrictSource (gradient index)‖ ≤ bound := by
    have hsingle := Finset.single_le_sum (s := (Finset.univ : Finset SpatialIndex))
      (f := fun next => ‖restrictSource (gradient next)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ index)
    dsimp only [bound]
    linarith [norm_nonneg localSource, norm_nonneg (restrictSource function)]
  have hsourceGradientBound (index : SpatialIndex) : ‖localSourceGradient index‖ ≤ bound := by
    have hsingle := Finset.single_le_sum (s := (Finset.univ : Finset SpatialIndex))
      (f := fun next => ‖localSourceGradient next‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ index)
    dsimp only [bound]
    linarith [norm_nonneg localSource, norm_nonneg (restrictSource function)]
  obtain ⟨_constant, _hnonnegative, hthirdEstimate⟩ := exists_uniform_boundary_third_derivatives
    operator hoperator htransport hzeroth base hbase hradius.le hinner hmiddle coefficients
  obtain ⟨hessian, third, hhessian, hthirdWeak, _hessianBound, _thirdBound⟩ :=
    hthirdEstimate (restrictSource function) localSource (fun index => restrictSource (gradient index))
      localSourceGradient bound hbound hlocalGradient hlocalSourceGradient hlocalSolution
      hvalueBound hgradientBound hsourceGradientBound
  have hupperSource : upper ⊆ sourceBall :=
    inter_subset_left.trans (ball_subset_ball (hinner.trans hmiddle).le)
  have hgradientOriginal (index : SpatialIndex) :
      (restrictL2 (Ω := upper) (extendL2 isOpen_ball.measurableSet (restrictSource (gradient index)))
        : SpatialPoint → ℝ) =ᵐ[volume.restrict upper] gradient index :=
    (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet
      (isOpen_openUpperHalfBall 0 base radius).measurableSet hupperSource _).trans
      (ae_restrict_of_ae_restrict_of_subset hupperSource (hrestrictSource (gradient index)))
  refine ⟨hessian, third, ?_, hthirdWeak⟩
  intro second
  have hclass : HasWeakGradOn upper
      (restrictL2 (Ω := upper) (extendL2 isOpen_ball.measurableSet (restrictSource (gradient second))))
      (fun first => (hessian first second : SpatialPoint → ℝ)) := by
    intro test htest hsupport hsubset first
    exact hhessian first second test htest hsupport hsubset
  exact hclass.congr_ae (hgradientOriginal second) (fun _ => Filter.EventuallyEq.rfl)

end JSPPenrose.WeakRegularizedSource
