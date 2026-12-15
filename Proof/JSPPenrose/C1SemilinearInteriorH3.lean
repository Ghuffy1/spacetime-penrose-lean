module

public import JSPPenrose.CoordinateWeakSourceH1
public import JSPPenrose.BoundarySemilinearBootstrap
public import JSPPenrose.InteriorScalarFirstJet
public import JSPPenrose.WeakHopfC1

/-!
An actual C1 solution of the regularized semilinear weak equation has
local L2 weak derivatives through order three. The Hessian comes from the
linear H2 theorem. It is then used to establish genuine H1 regularity of
the nonlinear source before applying the differentiated elliptic estimate.

This is an interior regularity statement for one fixed nonzero scale.
It does not assert a scale-independent estimate or existence of a solution.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.WeakRegularizedSource

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.BoundaryH3

/-- Convert an L2 weak Fréchet derivative into its coordinate weak gradient. -/
theorem exists_L2_coordinate_weak_gradient
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (function : SpatialPoint → ℝ) (derivative : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hderivative : MemLp derivative 2 (volume.restrict region))
    (hweak : EllipticPdes.HasWeakFDerivOn ⟨region, hregion⟩ function derivative volume) :
    ∃ gradient : SpatialIndex → SpatialPoint → ℝ,
      (∀ index, MemLp (gradient index) 2 (volume.restrict region)) ∧
      HasWeakGradOn region function gradient := by
  let gradient (index : SpatialIndex) (point : SpatialPoint) := derivative point (spatialDirection index)
  have hmem (index : SpatialIndex) : MemLp (gradient index) 2 (volume.restrict region) := by
    refine hderivative.of_le_mul (c := 1)
      (hderivative.aestronglyMeasurable.apply_continuousLinearMap (spatialDirection index)) ?_
    filter_upwards with point
    simpa only [gradient, spatialDirection, PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one, one_mul]
      using (derivative point).le_opNorm (spatialDirection index)
  refine ⟨gradient, hmem, ?_⟩
  intro test htest hsupport hsubset index
  have hdirection := hweak (spatialDirection index)
  have hlocalFunction := (hweak 0).locallyIntegrableOn_fun
  have hlocalDerivative := hdirection.locallyIntegrableOn
  exact (hasWeakDerivAlong_iff_hasWeakLineDerivOn hregion
    hlocalFunction hlocalDerivative).mpr hdirection test htest hsupport hsubset

theorem weighted_source_continuousOn_of_C1
    (compact : Set SpatialPoint) (coefficient : TensorField)
    (weight regularizer forcing function : SpatialPoint → ℝ) (scale : ℝ)
    (hcoefficient : ∀ point ∈ compact, ContDiffAt ℝ 1 coefficient point)
    (hweight : ∀ point ∈ compact, ContDiffAt ℝ 1 weight point)
    (hregularizer : ∀ point ∈ compact, ContDiffAt ℝ 1 regularizer point)
    (hforcing : ∀ point ∈ compact, ContDiffAt ℝ 1 forcing point)
    (hfunction : ∀ point ∈ compact, ContDiffAt ℝ 1 function point) :
    ContinuousOn (RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function scale)
      compact := by
  have hgradient : ContinuousOn (gradient function) compact := by
    unfold gradient
    apply (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
    exact fun point hp => ((hfunction point hp).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have hoperator : ContinuousOn (fun point => Elliptic.matrixCLM (coefficient point)) compact :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn
      (fun point hp => (hcoefficient point hp).continuousAt.continuousWithinAt)
  have hquadratic : ContinuousOn (fun point =>
      ⟪Elliptic.matrixCLM (coefficient point) (gradient function point), gradient function point⟫) compact :=
    (hoperator.clm_apply hgradient).inner hgradient
  have hw : ContinuousOn weight compact :=
    fun point hp => (hweight point hp).continuousAt.continuousWithinAt
  have hz : ContinuousOn regularizer compact :=
    fun point hp => (hregularizer point hp).continuousAt.continuousWithinAt
  have hf : ContinuousOn forcing compact :=
    fun point hp => (hforcing point hp).continuousAt.continuousWithinAt
  exact hw.mul ((hquadratic.add ((continuousOn_const.mul hz).pow 2)).sqrt) |>.add
    (continuousOn_const.mul hf)

/-- The Hessian is derived from the weak equation before the regularized
source is differentiated. The output Hessian has its first index equal to
the differentiation direction, and its second equal to the first partial. -/
theorem exists_C1_semilinear_interior_third_weak_derivatives
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (base : SpatialPoint) {radius middleRadius sourceRadius outerRadius : ℝ}
    (hinner : radius < middleRadius) (hmiddle : middleRadius < sourceRadius)
    (houter : sourceRadius < outerRadius)
    (coefficients : InteriorFirstJetCoefficients operator base middleRadius)
    (coefficient : TensorField) (weight regularizer forcing function : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 1 coefficient point)
    (hweight : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 1 weight point)
    (hregularizer : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 1 regularizer point)
    (hforcing : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 1 forcing point)
    (hfunction : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 1 function point)
    (hcoercive : ∀ point ∈ closedBall base outerRadius, ∀ value : SpatialPoint,
      0 ≤ ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base outerRadius, regularizer point ≠ 0)
    (scale : ℝ) (hscale : scale ≠ 0)
    (hsolution : LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
      (RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function scale)
      function (fun index => partialD index function)) :
    ∃ hessian : SpatialIndex → SpatialIndex → L2D (ball base radius),
      ∃ third : SpatialIndex → SpatialIndex → SpatialIndex → L2D (ball base radius),
        (∀ first, HasWeakGradOn (ball base radius) (partialD first function)
          (fun direction => (hessian direction first : SpatialPoint → ℝ))) ∧
        (∀ first second, HasWeakGradOn (ball base radius) (hessian first second)
          (fun direction => (third first second direction : SpatialPoint → ℝ))) := by
  let source := RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function scale
  let outer := ball base outerRadius
  let sourceBall := ball base sourceRadius
  let sourceCompact := closedBall base sourceRadius
  have hsourceOuter : sourceBall ⊆ outer := ball_subset_ball houter.le
  have hsourceCompactOuter : sourceCompact ⊆ outer := closedBall_subset_ball houter
  have hsourceCompact : sourceCompact ⊆ closedBall base outerRadius := closedBall_subset_closedBall houter.le
  have hsourceInner : ball base radius ⊆ sourceBall := ball_subset_ball (hinner.trans hmiddle).le
  have hvalueMem : MemLp function 2 (volume.restrict outer) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall base outerRadius)
      ball_subset_closedBall (fun point hp => (hfunction point hp).continuousAt.continuousWithinAt) 2
  have hpartialContinuous (index : SpatialIndex) : ContinuousOn (partialD index function)
      (closedBall base outerRadius) := by
    intro point hp
    exact (((hfunction point hp).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  have hgradientMem (index : SpatialIndex) : MemLp (partialD index function) 2 (volume.restrict outer) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall base outerRadius)
      ball_subset_closedBall (hpartialContinuous index) 2
  have hsourceMem : MemLp source 2 (volume.restrict outer) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall base outerRadius)
      ball_subset_closedBall (weighted_source_continuousOn_of_C1 _ _ _ _ _ _ _
        hcoefficient hweight hregularizer hforcing hfunction) 2
  have hfunctionOn : ContDiffOn ℝ 1 function outer :=
    fun point hp => (hfunction point (ball_subset_closedBall hp)).contDiffWithinAt
  have hgradientWeak := hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball hfunctionOn
  let valueClass := hvalueMem.toLp function
  let gradientClass (index : SpatialIndex) := (hgradientMem index).toLp (partialD index function)
  let sourceClass := hsourceMem.toLp source
  let U : H1amb outer := WithLp.toLp 2 (Fin.cons valueClass gradientClass)
  have hlocal : IsLocalWeakSolution operator outer U sourceClass :=
    isLocalWeakSolution_of_localWeakSol operator hvalueMem hgradientMem hsourceMem
      hgradientWeak hsolution
  obtain ⟨h2Constant, hh2Constant, h2Estimate⟩ :=
    interior_H2_estimate_W12_of_isLipCoeff (n := 2) operator isOpen_ball hoperator
      (isCompact_closedBall base sourceRadius) hsourceCompactOuter
  have h2 (first second : SpatialIndex) : ∃ value : L2D sourceCompact,
      HasWeakDerivOn sourceCompact first
        (restrictL2 (Ω := sourceCompact) (extendL2 isOpen_ball.measurableSet (gradientClass second))) value := by
    obtain ⟨value, hweak, -⟩ := h2Estimate U sourceClass hlocal first second
    refine ⟨value, ?_⟩
    have hcomponent : U second.succ = gradientClass second := rfl
    simpa only [hcomponent] using hweak
  choose hessianCompact hhessianCompact using h2
  let hessianSource (first second : SpatialIndex) : L2D sourceBall :=
    restrictL2 (Ω := sourceBall) (extendL2 isClosed_closedBall.measurableSet (hessianCompact first second))
  have hgradientRep (index : SpatialIndex) :
      (restrictL2 (Ω := sourceCompact) (extendL2 isOpen_ball.measurableSet (gradientClass index))
          : SpatialPoint → ℝ) =ᵐ[volume.restrict sourceBall] partialD index function := by
    have hrestrict :
        (restrictL2 (Ω := sourceCompact) (extendL2 isOpen_ball.measurableSet (gradientClass index))
          : SpatialPoint → ℝ) =ᵐ[volume.restrict sourceBall] (gradientClass index : SpatialPoint → ℝ) :=
      ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall : sourceBall ⊆ sourceCompact)
        (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isClosed_closedBall.measurableSet
          hsourceCompactOuter (gradientClass index))
    exact hrestrict.trans (ae_restrict_of_ae_restrict_of_subset hsourceOuter (hgradientMem index).coeFn_toLp)
  have hhessianSource (second : SpatialIndex) : HasWeakGradOn sourceBall (partialD second function)
      (fun first => (hessianSource first second : SpatialPoint → ℝ)) := by
    intro test htest hsupport hsubset first
    have hweak := weakDerivativeOn_restrict_of_ae_eq ball_subset_closedBall first
      (hgradientRep second) (hhessianCompact first second)
    have hrep := coeFn_restrictL2_extendL2_of_subset isClosed_closedBall.measurableSet
      isOpen_ball.measurableSet (ball_subset_closedBall : sourceBall ⊆ sourceCompact)
      (hessianCompact first second)
    have hequal : (∫ point in sourceBall, hessianSource first second point * test point) =
        ∫ point in sourceBall, hessianCompact first second point * test point := by
      apply integral_congr_ae
      filter_upwards [hrep] with point hp
      change hessianSource first second point = hessianCompact first second point at hp
      change hessianSource first second point * test point = _
      rw [hp]
    change (∫ point in sourceBall, partialD second function point * partialD first test point) =
      -(∫ point in sourceBall, hessianSource first second point * test point)
    rw [hequal]
    exact hweak test htest hsupport hsubset
  obtain ⟨sourceDerivative, hsourceWeak, hsourceL2, hsourceDerivativeL2⟩ :=
    exists_C1_scalar_source_weak_H1 sourceBall sourceCompact isOpen_ball
      (isCompact_closedBall base sourceRadius) ball_subset_closedBall
      coefficient weight regularizer forcing function
      (fun point hp => hcoefficient point (hsourceCompact hp))
      (fun point hp => hweight point (hsourceCompact hp))
      (fun point hp => hregularizer point (hsourceCompact hp))
      (fun point hp => hforcing point (hsourceCompact hp))
      (fun point hp => hfunction point (hsourceCompact hp))
      (fun first second point => hessianSource second first point)
      hhessianSource (fun first second => Lp.memLp (hessianSource second first))
      (fun point hp => hcoercive point (hsourceCompact hp))
      (fun point hp => hregularizerNonzero point (hsourceCompact hp)) scale hscale
  obtain ⟨sourceGradient, hsourceGradientL2, hsourceGradientWeak⟩ :=
    exists_L2_coordinate_weak_gradient sourceBall isOpen_ball source sourceDerivative
      hsourceDerivativeL2 hsourceWeak
  have hvalueL2 := hvalueMem.mono_measure (Measure.restrict_mono hsourceOuter le_rfl)
  have hgradientL2 (index : SpatialIndex) :=
    (hgradientMem index).mono_measure (Measure.restrict_mono hsourceOuter le_rfl)
  let localValue := hvalueL2.toLp function
  let localGradient (index : SpatialIndex) := (hgradientL2 index).toLp (partialD index function)
  let localSource := hsourceL2.toLp source
  let localSourceGradient (index : SpatialIndex) := (hsourceGradientL2 index).toLp (sourceGradient index)
  have hlocalGradient : HasWeakGradOn sourceBall function (fun index => partialD index function) :=
    hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball (hfunctionOn.mono hsourceOuter)
  have hlocalGradientClass (index : SpatialIndex) : HasWeakDerivOn sourceBall index
      localValue (localGradient index) :=
    hasWeakDerivOn_of_hasWeakGradOn_toLp hvalueL2 hgradientL2 hlocalGradient index
  have hlocalSourceClass (index : SpatialIndex) : HasWeakDerivOn sourceBall index
      localSource (localSourceGradient index) :=
    hasWeakDerivOn_of_hasWeakGradOn_toLp hsourceL2 hsourceGradientL2 hsourceGradientWeak index
  have hlocalSolution : LocalWeakSol sourceBall operator.a operator.b operator.c
      localSource localValue (fun index => localGradient index) := by
    apply localWeakSol_congr_representatives operator hvalueL2.coeFn_toLp.symm
      hsourceL2.coeFn_toLp.symm (fun index => (hgradientL2 index).coeFn_toLp.symm)
    exact WeakComparison.localWeakSol_restrict hsourceOuter hsolution
  let bound : ℝ := ‖localSource‖ + ‖localValue‖ +
    (∑ index, ‖localGradient index‖) + ∑ index, ‖localSourceGradient index‖
  have hbound : 0 ≤ bound := by dsimp only [bound]; positivity
  have hgradientSum : 0 ≤ ∑ index : SpatialIndex, ‖localGradient index‖ :=
    Finset.sum_nonneg (s := (Finset.univ : Finset SpatialIndex))
      (fun index _ => norm_nonneg (localGradient index))
  have hsourceGradientSum : 0 ≤ ∑ index : SpatialIndex, ‖localSourceGradient index‖ :=
    Finset.sum_nonneg (s := (Finset.univ : Finset SpatialIndex))
      (fun index _ => norm_nonneg (localSourceGradient index))
  have hvalueBound : ‖localSource‖ + ‖localValue‖ ≤ bound := by
    dsimp only [bound]
    linarith
  have hgradientBound (index : SpatialIndex) : ‖localGradient index‖ ≤ bound := by
    have hsingle : ‖localGradient index‖ ≤ ∑ next : SpatialIndex, ‖localGradient next‖ :=
      Finset.single_le_sum (s := (Finset.univ : Finset SpatialIndex))
        (fun next _ => norm_nonneg (localGradient next)) (Finset.mem_univ index)
    dsimp only [bound]
    linarith [norm_nonneg localSource, norm_nonneg localValue]
  have hsourceGradientBound (index : SpatialIndex) : ‖localSourceGradient index‖ ≤ bound := by
    have hsingle : ‖localSourceGradient index‖ ≤ ∑ next : SpatialIndex, ‖localSourceGradient next‖ :=
      Finset.single_le_sum (s := (Finset.univ : Finset SpatialIndex))
        (fun next _ => norm_nonneg (localSourceGradient next)) (Finset.mem_univ index)
    dsimp only [bound]
    linarith [norm_nonneg localSource, norm_nonneg localValue]
  obtain ⟨constant, hconstant, hthirdEstimate⟩ := exists_uniform_interior_third_derivatives
    operator hoperator htransport hzeroth base hinner hmiddle coefficients
  obtain ⟨hessian, third, hhessian, hthird, -, -⟩ := hthirdEstimate localValue localSource
    localGradient localSourceGradient bound hbound hlocalGradientClass hlocalSourceClass
    hlocalSolution hvalueBound hgradientBound hsourceGradientBound
  refine ⟨hessian, third, ?_, hthird⟩
  intro second
  have hrep (index : SpatialIndex) :
      (restrictL2 (Ω := ball base radius) (extendL2 isOpen_ball.measurableSet (localGradient index))
          : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)] partialD index function :=
    (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
      hsourceInner (localGradient index)).trans
        (ae_restrict_of_ae_restrict_of_subset hsourceInner (hgradientL2 index).coeFn_toLp)
  have hclass : HasWeakGradOn (ball base radius)
      (restrictL2 (Ω := ball base radius) (extendL2 isOpen_ball.measurableSet (localGradient second)))
      (fun first => (hessian first second : SpatialPoint → ℝ)) := by
    intro test htest hsupport hsubset first
    exact hhessian first second test htest hsupport hsubset
  exact hclass.congr_ae (hrep second) (fun _ => EventuallyEq.rfl)

end JSPPenrose.WeakRegularizedSource
