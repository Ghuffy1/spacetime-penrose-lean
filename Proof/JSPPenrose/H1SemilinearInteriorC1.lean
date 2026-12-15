module

public import JSPPenrose.CompactMetricWeakSource
public import JSPPenrose.WeakH3C1Representative
public import JSPPenrose.C1SemilinearInteriorH3
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
An actual H1 weak solution of the regularized metric equation has a C1
representative on a smaller ball. The first H2 estimate supplies the
H1 gradient used in the unbounded-vector source chain rule.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.WeakRegularizedSource

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding JSPPenrose.BoundaryH3

theorem exists_C1_representative_of_regularized_H1_solution
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (base : SpatialPoint) {radius h3Radius middleRadius sourceRadius outerRadius : ℝ}
    (hradius : 0 < radius) (hfirst : radius < h3Radius) (hsecond : h3Radius < middleRadius)
    (hthird : middleRadius < sourceRadius) (houter : sourceRadius < outerRadius)
    (coefficients : InteriorFirstJetCoefficients operator base middleRadius)
    (coefficient : TensorField) (weight regularizer forcing : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ closedBall base sourceRadius, ContDiffAt ℝ 1 coefficient point)
    (hweight : ∀ point ∈ closedBall base sourceRadius, ContDiffAt ℝ 1 weight point)
    (hregularizer : ∀ point ∈ closedBall base sourceRadius, ContDiffAt ℝ 1 regularizer point)
    (hforcing : ∀ point ∈ closedBall base sourceRadius, ContDiffAt ℝ 1 forcing point)
    (hsymmetric : ∀ point ∈ closedBall base sourceRadius,
      (Elliptic.matrixCLM (coefficient point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ closedBall base sourceRadius, ∀ vector : SpatialPoint, vector ≠ 0 →
      0 < ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base sourceRadius, regularizer point ≠ 0)
    (function source : L2D (ball base outerRadius))
    (gradient : SpatialIndex → L2D (ball base outerRadius))
    (hgradient : ∀ index, HasWeakDerivOn (ball base outerRadius) index function (gradient index))
    (hsource : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base outerRadius)]
      fun point => weight point * RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
        (WithLp.toLp 2 (fun index => gradient index point)) (regularizer point) + forcing point)
    (hsolution : LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
      source function (fun index => gradient index)) :
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 representative (ball base radius) ∧
      representative =ᵐ[volume.restrict (ball base radius)] function ∧
      ∀ index, (fun point => partialD index representative point)
        =ᵐ[volume.restrict (ball base radius)] gradient index := by
  let outer := ball base outerRadius
  let sourceBall := ball base sourceRadius
  let sourceCompact := closedBall base sourceRadius
  let h3Ball := ball base h3Radius
  have hsourceOuter : sourceBall ⊆ outer := ball_subset_ball houter.le
  have hsourceCompactOuter : sourceCompact ⊆ outer := closedBall_subset_ball houter
  have h3Source : h3Ball ⊆ sourceBall := ball_subset_ball (hsecond.trans hthird).le
  have hsmallH3 : ball base radius ⊆ h3Ball := ball_subset_ball hfirst.le
  have hsourcePositive : 0 < sourceRadius := ((hradius.trans hfirst).trans hsecond).trans hthird
  have hsourceNonempty : sourceCompact.Nonempty := ⟨base, mem_closedBall_self hsourcePositive.le⟩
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
      (isCompact_closedBall base sourceRadius) hsourceCompactOuter
  have h2 (first second : SpatialIndex) : ∃ value : L2D sourceCompact,
      HasWeakDerivOn sourceCompact first
        (restrictL2 (Ω := sourceCompact) (extendL2 isOpen_ball.measurableSet (gradient second))) value := by
    obtain ⟨value, hweak, _hnorm⟩ := h2Estimate U source hlocal first second
    refine ⟨value, ?_⟩
    have hcomponent : U second.succ = gradient second := rfl
    simpa only [hcomponent] using hweak
  choose hessianCompact hhessianCompact using h2
  let hessian (first second : SpatialIndex) : L2D sourceBall :=
    restrictL2 (Ω := sourceBall) (extendL2 isClosed_closedBall.measurableSet (hessianCompact first second))
  let restrictSource (value : L2D outer) : L2D sourceBall :=
    restrictL2 (Ω := sourceBall) (extendL2 isOpen_ball.measurableSet value)
  have hrestrictSource (value : L2D outer) :
      (restrictSource value : SpatialPoint → ℝ) =ᵐ[volume.restrict sourceBall] value :=
    coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet hsourceOuter value
  have hgradientRep (index : SpatialIndex) :
      (restrictL2 (Ω := sourceCompact) (extendL2 isOpen_ball.measurableSet (gradient index))
        : SpatialPoint → ℝ) =ᵐ[volume.restrict sourceBall] gradient index :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall : sourceBall ⊆ sourceCompact)
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isClosed_closedBall.measurableSet
        hsourceCompactOuter (gradient index))
  have hhessian (second : SpatialIndex) : HasWeakGradOn sourceBall (gradient second)
      (fun first => (hessian first second : SpatialPoint → ℝ)) := by
    intro test htest hsupport hsubset first
    have hweak := weakDerivativeOn_restrict_of_ae_eq ball_subset_closedBall first
      (hgradientRep second) (hhessianCompact first second)
    have hrep := coeFn_restrictL2_extendL2_of_subset isClosed_closedBall.measurableSet
      isOpen_ball.measurableSet (ball_subset_closedBall : sourceBall ⊆ sourceCompact)
      (hessianCompact first second)
    have hequal : (∫ point in sourceBall, hessian first second point * test point) =
        ∫ point in sourceBall, hessianCompact first second point * test point := by
      apply integral_congr_ae
      filter_upwards [hrep] with point hp
      rw [hp]
    change (∫ point in sourceBall, gradient second point * partialD first test point) =
      -(∫ point in sourceBall, hessian first second point * test point)
    rw [hequal]
    exact hweak test htest hsupport hsubset
  have hgradientMem (index : SpatialIndex) :
      MemLp (gradient index) 2 (volume.restrict sourceBall) :=
    (Lp.memLp (gradient index)).mono_measure (Measure.restrict_mono hsourceOuter le_rfl)
  let vector : SpatialPoint → SpatialPoint := fun point => WithLp.toLp 2 (fun index => gradient index point)
  have hvector : MemLp vector 2 (volume.restrict sourceBall) :=
    memLp_piLp_iff.mpr hgradientMem
  have hvectorWeak (index : SpatialIndex) : EllipticPdes.HasWeakFDerivOn ⟨sourceBall, isOpen_ball⟩
      (fun point => vector point index) (gradCLM (fun direction => hessian direction index)) volume :=
    (hasWeakGradOn_iff_hasWeakFDerivOn isOpen_ball
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hgradientMem index).integrable (by norm_num)).locallyIntegrable)
      (fun direction => locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp (hessian direction index)).integrable (by norm_num)).locallyIntegrable)).mp
      (hhessian index)
  have hvectorDerivative (index : SpatialIndex) :
      MemLp (gradCLM (fun direction => hessian direction index)) 2 (volume.restrict sourceBall) :=
    (memLp_gradCLM_of_forall (by norm_num) (fun direction => Lp.memLp (hessian direction index))).1
  obtain ⟨hsourceWeak, hsourceMem, hsourceDerivative⟩ := compact_metric_source_hasWeakFDerivOn
    sourceBall sourceCompact isOpen_ball (isCompact_closedBall base sourceRadius) hsourceNonempty
    ball_subset_closedBall coefficient weight regularizer forcing vector
    (fun index => gradCLM (fun direction => hessian direction index)) hcoefficient hweight
    hregularizer hforcing hvector hvectorWeak hvectorDerivative hsymmetric hpositive hregularizerNonzero
  let actualSource := fun point => weight point * RegularizedNorm.metricValue
    (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point) + forcing point
  let actualDerivative := metricSourceWeakDerivative coefficient vector regularizer weight forcing
    (fun first second => fderiv ℝ (fun point => coefficient point first second))
    (fun index => gradCLM (fun direction => hessian direction index))
    (fderiv ℝ regularizer) (fderiv ℝ weight) (fderiv ℝ forcing)
  obtain ⟨sourceGradient, hsourceGradientMem, hsourceGradientWeak⟩ :=
    exists_L2_coordinate_weak_gradient sourceBall isOpen_ball actualSource actualDerivative
      hsourceDerivative hsourceWeak
  let localSource := hsourceMem.toLp actualSource
  let localSourceGradient (index : SpatialIndex) :=
    (hsourceGradientMem index).toLp (sourceGradient index)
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
    Finset.sum_nonneg (s := (Finset.univ : Finset SpatialIndex)) (fun _ _ => norm_nonneg _)
  have hsourceGradientSum : 0 ≤ ∑ index : SpatialIndex, ‖localSourceGradient index‖ :=
    Finset.sum_nonneg (s := (Finset.univ : Finset SpatialIndex)) (fun _ _ => norm_nonneg _)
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
  obtain ⟨_constant, _hnonnegative, hthirdEstimate⟩ := exists_uniform_interior_third_derivatives
    operator hoperator htransport hzeroth base hsecond hthird coefficients
  obtain ⟨innerHessian, third, hinnerHessian, hthirdWeak, _hessianBound, _thirdBound⟩ :=
    hthirdEstimate (restrictSource function) localSource (fun index => restrictSource (gradient index))
      localSourceGradient bound hbound hlocalGradient hlocalSourceGradient hlocalSolution
      hvalueBound hgradientBound hsourceGradientBound
  let restrictH3 (value : L2D sourceBall) : L2D h3Ball :=
    restrictL2 (Ω := h3Ball) (extendL2 isOpen_ball.measurableSet value)
  have hrestrictH3 (value : L2D sourceBall) :
      (restrictH3 value : SpatialPoint → ℝ) =ᵐ[volume.restrict h3Ball] value :=
    coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet h3Source value
  have hinnerGradient : HasWeakGradOn h3Ball (restrictH3 (restrictSource function))
      (fun index => restrictH3 (restrictSource (gradient index))) := by
    intro test htest hsupport hsubset index
    exact hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet h3Source
      index (hlocalGradient index) test htest hsupport hsubset
  have hinnerFirst (index : SpatialIndex) : HasWeakGradOn h3Ball
      (restrictH3 (restrictSource (gradient index))) (fun direction => innerHessian direction index) := by
    intro test htest hsupport hsubset direction
    exact hinnerHessian direction index test htest hsupport hsubset
  obtain ⟨representative, hrepresentativeC1, hrepresentative, hfirstRep⟩ :=
    exists_C1_representative_of_weak_H3 base hradius hfirst (restrictH3 (restrictSource function))
      (fun index => restrictH3 (restrictSource (gradient index)))
      (fun index direction => innerHessian direction index)
      (fun index direction last => third direction index last)
      hinnerGradient hinnerFirst (fun index direction => hthirdWeak direction index)
      (Lp.memLp _) (fun _ => Lp.memLp _) (fun _ _ => Lp.memLp _) (fun _ _ _ => Lp.memLp _)
  have hrootRep := (hrestrictH3 (restrictSource function)).trans
    (ae_restrict_of_ae_restrict_of_subset h3Source (hrestrictSource function))
  have hgradientRep (index : SpatialIndex) := (hrestrictH3 (restrictSource (gradient index))).trans
    (ae_restrict_of_ae_restrict_of_subset h3Source (hrestrictSource (gradient index)))
  exact ⟨representative, hrepresentativeC1,
    hrepresentative.trans (ae_restrict_of_ae_restrict_of_subset hsmallH3 hrootRep), fun index =>
      (hfirstRep index).trans (ae_restrict_of_ae_restrict_of_subset hsmallH3 (hgradientRep index))⟩

end JSPPenrose.WeakRegularizedSource
