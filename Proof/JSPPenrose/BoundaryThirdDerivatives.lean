module

public import JSPPenrose.TangentialThirdDerivative
public import JSPPenrose.WeakNormalRecovery
public import JSPPenrose.WeakSolutionRestriction
public import JSPPenrose.WeakEquationExpansion

/-!
The third weak derivatives of a scalar divergence-equation solution on an
upper half-ball. Tangential differentiation of the reflected equation gives
every mixed third derivative. The expanded equation and weak division by
its positive normal coefficient give the remaining normal derivative.

All coefficient data are fixed before the scalar and its common L2 bound.
The final theorem obtains the Hessian from the Lipschitz H2 estimate.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal

namespace JSPPenrose.BoundaryH3

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection JSPPenrose.WeakNormalRecovery

/-- Fixed coefficient extensions used for tangential differentiation and
for normal recovery on the smaller upper half-ball. -/
structure BoundaryThirdDerivativeCoefficients
    (operator : FullEllipticOp 3) (base : SpatialPoint) (radius middleRadius : ℝ) where
  firstCoefficient : SpatialIndex → SpatialIndex → SpatialIndex → SpatialPoint → ℝ
  secondCoefficient : SpatialIndex → SpatialIndex → SpatialIndex → SpatialPoint → ℝ
  firstBound : ℝ
  secondBound : ℝ
  firstBound_nonneg : 0 ≤ firstBound
  secondBound_nonneg : 0 ≤ secondBound
  firstCoefficient_eq : ∀ direction, direction ≠ 0 → ∀ row column,
    coeffDa operator.toEllipticCoeff direction row column
      =ᵐ[volume.restrict (ball base middleRadius)] firstCoefficient direction row column
  coefficientPair : ∀ direction, direction ≠ 0 → ∀ row column,
    WeakBddPair column (firstCoefficient direction row column)
      (secondCoefficient direction row column)
  firstCoefficient_bound : ∀ direction, direction ≠ 0 → ∀ row column,
    ∀ᵐ point ∂volume, |firstCoefficient direction row column point| ≤ firstBound
  secondCoefficient_bound : ∀ direction, direction ≠ 0 → ∀ row column,
    ∀ᵐ point ∂volume, |secondCoefficient direction row column point| ≤ secondBound
  ellipticity : ℝ
  normalBound : ℝ
  ellipticity_pos : 0 < ellipticity
  normalBound_nonneg : 0 ≤ normalBound
  diagonal_contDiff : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
    ContDiffWithinAt ℝ 1 (fun other => operator.a other 0 0)
      (closedUpperHalfSpace (0 : SpatialIndex)) point
  diagonal_positive : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
    ellipticity ≤ operator.a point 0 0
  diagonal_derivative_bound : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
    |withinPartial 0 0 (fun other => operator.a other 0 0) point| ≤ normalBound
  normalWeights : NormalRecoveryTerm (0 : SpatialIndex) → SpatialPoint → ℝ
  normalWeightDerivatives : NormalRecoveryTerm (0 : SpatialIndex) → SpatialPoint → ℝ
  normalWeightBounds : NormalRecoveryTerm (0 : SpatialIndex) → ℝ
  normalDerivativeBounds : NormalRecoveryTerm (0 : SpatialIndex) → ℝ
  normalWeightBounds_nonneg : ∀ index, 0 ≤ normalWeightBounds index
  normalDerivativeBounds_nonneg : ∀ index, 0 ≤ normalDerivativeBounds index
  normalWeightPair : ∀ index, WeakBddPair 0 (normalWeights index) (normalWeightDerivatives index)
  normalWeights_bound : ∀ index, ∀ᵐ point ∂volume,
    |normalWeights index point| ≤ normalWeightBounds index
  normalWeightDerivatives_bound : ∀ index, ∀ᵐ point ∂volume,
    |normalWeightDerivatives index point| ≤ normalDerivativeBounds index
  sourceWeight_eq : normalWeights (Sum.inl ()) = fun _ => -1
  gradientWeight_eq : ∀ pair : SpatialIndex × SpatialIndex,
    normalWeights (Sum.inr (Sum.inl pair))
      =ᵐ[volume.restrict (openUpperHalfBall 0 base radius)]
        (fun point => -coeffDa operator.toEllipticCoeff pair.2 pair.1 pair.2 point)
  hessianWeight_eq : ∀ pair : {pair : SpatialIndex × SpatialIndex // pair ≠ (0, 0)},
    normalWeights (Sum.inr (Sum.inr pair))
      =ᵐ[volume.restrict (openUpperHalfBall 0 base radius)]
        (fun point => -operator.a point pair.val.1 pair.val.2)

theorem restrictL2_extendL2_trans
    {larger middle smaller : Set SpatialPoint}
    (hlarger : MeasurableSet larger) (hmiddle : MeasurableSet middle)
    (hsmaller : MeasurableSet smaller) (hsmallMiddle : smaller ⊆ middle)
    (hmiddleLarger : middle ⊆ larger) (function : L2D larger) :
    restrictL2 (Ω := smaller) (extendL2 hmiddle
      (restrictL2 (Ω := middle) (extendL2 hlarger function))) =
        restrictL2 (Ω := smaller) (extendL2 hlarger function) := by
  apply Lp.ext
  have hmiddleRestricted :
      (restrictL2 (Ω := middle) (extendL2 hlarger function) : SpatialPoint → ℝ)
        =ᵐ[volume.restrict smaller] (function : SpatialPoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset hsmallMiddle
      (coeFn_restrictL2_extendL2_of_subset hlarger hmiddle hmiddleLarger function)
  exact (coeFn_restrictL2_extendL2_of_subset hmiddle hsmaller hsmallMiddle _).trans
    (hmiddleRestricted.trans
        (coeFn_restrictL2_extendL2_of_subset hlarger hsmaller
          (hsmallMiddle.trans hmiddleLarger) function).symm)

theorem weakDerivOn_of_hasWeakDerivAlong
    {larger smaller : Set SpatialPoint} (hsubset : smaller ⊆ larger)
    (direction : SpatialIndex) {function derivative : SpatialPoint → ℝ}
    {functionClass derivativeClass : L2D smaller}
    (hfunction : (functionClass : SpatialPoint → ℝ) =ᵐ[volume.restrict smaller] function)
    (hderivative : (derivativeClass : SpatialPoint → ℝ) =ᵐ[volume.restrict smaller] derivative)
    (hweak : HasWeakDerivAlong volume (EuclideanSpace.single direction 1)
      larger function derivative) :
    HasWeakDerivOn smaller direction functionClass derivativeClass := by
  intro test htest hsupport htarget
  have hpartialTarget := (tsupport_partialD_subset direction test).trans htarget
  have htestLarger := htarget.trans hsubset
  have hpartialLarger := hpartialTarget.trans hsubset
  have h := hweak test htest hsupport htestLarger
  change (∫ point in larger, function point * partialD direction test point) =
    -(∫ point in larger, derivative point * test point) at h
  have hleft : (∫ point in smaller, functionClass point * partialD direction test point) =
      ∫ point in smaller, function point * partialD direction test point :=
    integral_congr_ae (hfunction.mono fun point hpoint => by dsimp only; rw [hpoint])
  have hright : (∫ point in smaller, derivativeClass point * test point) =
      ∫ point in smaller, derivative point * test point :=
    integral_congr_ae (hderivative.mono fun point hpoint => by dsimp only; rw [hpoint])
  rw [hleft, hright,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
      rw [image_eq_zero_of_notMem_tsupport (fun hmem => hpoint (hpartialTarget hmem)), mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
      rw [image_eq_zero_of_notMem_tsupport (fun hmem => hpoint (htarget hmem)), mul_zero])]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
      rw [image_eq_zero_of_notMem_tsupport (fun hmem => hpoint (hpartialLarger hmem)), mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
      rw [image_eq_zero_of_notMem_tsupport (fun hmem => hpoint (htestLarger hmem)), mul_zero])] at h
  exact h

theorem exists_uniform_boundary_third_derivatives_of_H2
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (base : SpatialPoint) (hbase : base 0 = 0) {radius middleRadius : ℝ}
    (hradius : 0 ≤ radius) (hradii : radius < middleRadius)
    (coefficients : BoundaryThirdDerivativeCoefficients operator base radius middleRadius) :
    ∃ constant ≥ (0 : ℝ), ∀
      (function source : L2D (ball base middleRadius))
      (gradient : SpatialIndex → L2D (ball base middleRadius))
      (hessian : SpatialIndex → SpatialIndex → L2D (ball base middleRadius))
      (sourceGradient : SpatialIndex → L2D (ball base middleRadius))
      (bound : ℝ), 0 ≤ bound →
      (∀ index, HasWeakDerivOn (ball base middleRadius) index function (gradient index)) →
      (∀ first second, HasWeakDerivOn (ball base middleRadius) first
        (gradient second) (hessian first second)) →
      (∀ index, HasWeakDerivOn (ball base middleRadius) index source (sourceGradient index)) →
      LocalWeakSol (ball base middleRadius) operator.a operator.b operator.c source function
        (fun index => gradient index) →
      ‖source‖ ≤ bound → (∀ index, ‖gradient index‖ ≤ bound) →
      (∀ first second, ‖hessian first second‖ ≤ bound) →
      (∀ index, ‖sourceGradient index‖ ≤ bound) →
      ∃ third : SpatialIndex → SpatialIndex → SpatialIndex →
        L2D (openUpperHalfBall 0 base radius),
        (∀ first second, HasWeakGradOn (openUpperHalfBall 0 base radius)
          (restrictL2 (Ω := openUpperHalfBall 0 base radius)
            (extendL2 isOpen_ball.measurableSet (hessian first second)) : SpatialPoint → ℝ)
          (fun direction => (third first second direction : SpatialPoint → ℝ))) ∧
        ∀ first second direction, ‖third first second direction‖ ≤ constant * bound := by
  classical
  let upper := openUpperHalfBall (0 : SpatialIndex) base radius
  have hupperOpen : IsOpen upper := isOpen_openUpperHalfBall 0 base radius
  have hupperBall : upper ⊆ ball base radius := inter_subset_left
  have hupperMiddle : upper ⊆ ball base middleRadius :=
    hupperBall.trans (ball_subset_ball hradii.le)
  have hupperCompact : upper ⊆ closedBall base radius := hupperBall.trans ball_subset_closedBall
  obtain ⟨tangentialConstant, htangentialNonnegative, htangential⟩ :=
    exists_uniform_directional_third_weak_derivatives_on_ball operator hoperator htransport hzeroth
      base hradii coefficients.firstBound coefficients.secondBound
      coefficients.firstBound_nonneg coefficients.secondBound_nonneg
  let normalConstant : ℝ := coefficients.ellipticity⁻¹ *
      (∑ index : NormalRecoveryTerm (0 : SpatialIndex),
        (coefficients.normalDerivativeBounds index +
          coefficients.normalWeightBounds index * (1 + tangentialConstant))) +
      coefficients.normalBound / coefficients.ellipticity
  have hnormalNonnegative : 0 ≤ normalConstant := by
    dsimp [normalConstant]
    apply add_nonneg
    · apply mul_nonneg (inv_nonneg.mpr coefficients.ellipticity_pos.le)
      apply Finset.sum_nonneg
      intro index _
      exact add_nonneg (coefficients.normalDerivativeBounds_nonneg index)
        (mul_nonneg (coefficients.normalWeightBounds_nonneg index)
          (by linarith only [htangentialNonnegative]))
    · exact div_nonneg coefficients.normalBound_nonneg coefficients.ellipticity_pos.le
  refine ⟨tangentialConstant + normalConstant, add_nonneg htangentialNonnegative hnormalNonnegative, ?_⟩
  intro function source gradient hessian sourceGradient bound hbound hgradient hhessian
    hsourceGradient hsolution hsourceBound hgradientBound hhessianBound hsourceGradientBound
  let restrictUpper : L2D (ball base middleRadius) → L2D upper :=
    fun value => restrictL2 (Ω := upper) (extendL2 isOpen_ball.measurableSet value)
  let hessianUpper : SpatialIndex → SpatialIndex → L2D upper :=
    fun first second => restrictUpper (hessian first second)
  have hrestrictNorm (value : L2D (ball base middleRadius)) : ‖restrictUpper value‖ ≤ ‖value‖ :=
    norm_restrictL2_extendL2_le isOpen_ball.measurableSet value
  have hrestrictRep (value : L2D (ball base middleRadius)) :
      (restrictUpper value : SpatialPoint → ℝ) =ᵐ[volume.restrict upper] value :=
    coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet hupperOpen.measurableSet hupperMiddle value
  have hhessianUpper (first second : SpatialIndex) : HasWeakDerivOn upper first
      (restrictUpper (gradient second)) (hessianUpper first second) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet hupperOpen.measurableSet
      hupperMiddle first (hhessian first second)
  have hsymmetry := weak_hessian_symmetric_on_open isOpen_ball
    function gradient hessian hgradient hhessian
  have hsymmetryUpper (first second : SpatialIndex) :
      hessianUpper first second = hessianUpper second first := by
    dsimp [hessianUpper]
    rw [hsymmetry first second]
  have hmixed (direction : SpatialIndex) (hdirection : direction ≠ 0)
      (first last : SpatialIndex) : ∃ derivative : L2D upper,
      HasWeakDerivOn upper last (hessianUpper first direction) derivative ∧
      HasWeakDerivOn upper direction (hessianUpper first last) derivative ∧
      ‖derivative‖ ≤ tangentialConstant * bound := by
    obtain ⟨derivative, _, hlast, hdirectionWeak, hnorm⟩ :=
      htangential direction (coefficients.firstCoefficient direction)
        (coefficients.secondCoefficient direction)
        (coefficients.firstCoefficient_eq direction hdirection)
        (coefficients.coefficientPair direction hdirection)
        (coefficients.firstCoefficient_bound direction hdirection)
        (coefficients.secondCoefficient_bound direction hdirection)
        function gradient hessian source (sourceGradient direction) bound hgradient hhessian
        (hsourceGradient direction) hsolution hgradientBound hhessianBound
        (hsourceGradientBound direction) first last
    let upperDerivative : L2D upper :=
      restrictL2 (Ω := upper) (extendL2 (isCompact_closedBall base radius).isClosed.measurableSet derivative)
    have hderivativeRep : (upperDerivative : SpatialPoint → ℝ) =ᵐ[volume.restrict upper] derivative :=
      coeFn_restrictL2_extendL2_of_subset (isCompact_closedBall base radius).isClosed.measurableSet
        hupperOpen.measurableSet hupperCompact derivative
    refine ⟨upperDerivative,
      weakDerivOn_of_hasWeakDerivAlong hupperBall last
        (hrestrictRep (hessian first direction)) hderivativeRep hlast,
      weakDerivOn_of_hasWeakDerivAlong hupperBall direction
        (hrestrictRep (hessian first last)) hderivativeRep hdirectionWeak, ?_⟩
    exact (norm_restrictL2_extendL2_le
      (isCompact_closedBall base radius).isClosed.measurableSet derivative).trans hnorm
  choose mixed hmixedLast hmixedDirection hmixedNorm using hmixed
  have hnormalMixed (first second : SpatialIndex) (hpair : (first, second) ≠ (0, 0)) :
      ∃ derivative : L2D upper, HasWeakDerivOn upper 0 (hessianUpper first second) derivative ∧
        ‖derivative‖ ≤ tangentialConstant * bound := by
    by_cases hsecond : second = 0
    · subst second
      have hfirst : first ≠ 0 := by
        intro hfirst
        exact hpair (by rw [hfirst])
      refine ⟨mixed first hfirst 0 0, ?_, hmixedNorm first hfirst 0 0⟩
      simpa only [hsymmetryUpper 0 first] using hmixedLast first hfirst 0 0
    · exact ⟨mixed second hsecond first 0, hmixedLast second hsecond first 0,
        hmixedNorm second hsecond first 0⟩
  choose normalMixed hnormalMixedWeak hnormalMixedNorm using hnormalMixed
  have hswapped (pair : {pair : SpatialIndex × SpatialIndex // pair ≠ (0, 0)}) :
      (pair.val.2, pair.val.1) ≠ (0, 0) := by
    intro hequal
    apply pair.property
    apply Prod.ext
    · exact congrArg Prod.snd hequal
    · exact congrArg Prod.fst hequal
  let normalDerivatives : NormalRecoveryTerm (0 : SpatialIndex) → L2D upper
    | Sum.inl _ => restrictUpper (sourceGradient 0)
    | Sum.inr (Sum.inl pair) => hessianUpper 0 pair.1
    | Sum.inr (Sum.inr pair) => normalMixed pair.val.2 pair.val.1 (hswapped pair)
  have hnormalSource : HasWeakDerivOn upper 0 (restrictUpper source)
      (normalDerivatives (Sum.inl ())) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet hupperOpen.measurableSet
      hupperMiddle 0 (hsourceGradient 0)
  have hnormalGradient (pair : SpatialIndex × SpatialIndex) : HasWeakDerivOn upper 0
      (restrictUpper (gradient pair.1)) (normalDerivatives (Sum.inr (Sum.inl pair))) :=
    hhessianUpper 0 pair.1
  have hnormalHessian (pair : {pair : SpatialIndex × SpatialIndex // pair ≠ (0, 0)}) :
      HasWeakDerivOn upper 0 (hessianUpper pair.val.2 pair.val.1)
        (normalDerivatives (Sum.inr (Sum.inr pair))) :=
    hnormalMixedWeak pair.val.2 pair.val.1 (hswapped pair)
  have hsolutionUpper : LocalWeakSol upper operator.a operator.b operator.c
      (restrictUpper source) (restrictUpper function) (fun index => restrictUpper (gradient index)) :=
    localWeakSol_restrictL2 isOpen_ball.measurableSet hupperOpen.measurableSet hupperMiddle
      operator function source gradient hsolution
  have hsolutionZero : LocalWeakSol upper operator.a (fun _ _ => 0) (fun _ => 0)
      (restrictUpper source) (restrictUpper function) (fun index => restrictUpper (gradient index)) := by
    simpa only [htransport, hzeroth] using hsolutionUpper
  have hequation := weak_equation_expanded_ae hupperOpen operator hoperator
    (restrictUpper function) (restrictUpper source) (fun index => restrictUpper (gradient index))
    hessianUpper hhessianUpper hsolutionZero
  obtain ⟨normalThird, hnormalThird, _, hnormalNorm⟩ :=
    exists_pure_normal_third_derivative_of_expanded_equation_on_upperHalfBall
      (0 : SpatialIndex) base hbase radius hradius
      (fun row column point => operator.a point row column)
      (fun row column => coeffDa operator.toEllipticCoeff column row column)
      coefficients.diagonal_contDiff coefficients.ellipticity coefficients.normalBound
      coefficients.ellipticity_pos coefficients.diagonal_positive coefficients.diagonal_derivative_bound
      (restrictUpper source) (fun index => restrictUpper (gradient index)) hessianUpper
      coefficients.normalWeights coefficients.normalWeightDerivatives
      coefficients.normalWeightBounds coefficients.normalDerivativeBounds
      coefficients.normalWeightPair coefficients.normalWeights_bound coefficients.normalWeightDerivatives_bound
      coefficients.sourceWeight_eq coefficients.gradientWeight_eq coefficients.hessianWeight_eq
      normalDerivatives hnormalSource hnormalGradient hnormalHessian hequation
  let terms : NormalRecoveryTerm (0 : SpatialIndex) → L2D upper
    | Sum.inl _ => restrictUpper source
    | Sum.inr (Sum.inl pair) => restrictUpper (gradient pair.1)
    | Sum.inr (Sum.inr pair) => hessianUpper pair.val.2 pair.val.1
  have htermsBound (index : NormalRecoveryTerm (0 : SpatialIndex)) : ‖terms index‖ ≤ bound := by
    rcases index with _ | pair | pair
    · exact (hrestrictNorm source).trans hsourceBound
    · exact (hrestrictNorm (gradient pair.1)).trans (hgradientBound pair.1)
    · exact (hrestrictNorm (hessian pair.val.2 pair.val.1)).trans (hhessianBound _ _)
  have hknownDerivativeBound (index : NormalRecoveryTerm (0 : SpatialIndex)) :
      ‖normalDerivatives index‖ ≤ (1 + tangentialConstant) * bound := by
    rcases index with _ | pair | pair
    · exact ((hrestrictNorm (sourceGradient 0)).trans (hsourceGradientBound 0)).trans
        (by nlinarith [mul_nonneg htangentialNonnegative hbound])
    · exact ((hrestrictNorm (hessian 0 pair.1)).trans (hhessianBound 0 pair.1)).trans
        (by nlinarith [mul_nonneg htangentialNonnegative hbound])
    · exact (hnormalMixedNorm pair.val.2 pair.val.1 (hswapped pair)).trans
        (by nlinarith [hbound])
  have hsumBound :
      (∑ index : NormalRecoveryTerm (0 : SpatialIndex),
        (coefficients.normalDerivativeBounds index * ‖terms index‖ +
          coefficients.normalWeightBounds index * ‖normalDerivatives index‖)) ≤
      (∑ index : NormalRecoveryTerm (0 : SpatialIndex),
        (coefficients.normalDerivativeBounds index +
          coefficients.normalWeightBounds index * (1 + tangentialConstant))) * bound := by
    calc
      _ ≤ ∑ index : NormalRecoveryTerm (0 : SpatialIndex),
          (coefficients.normalDerivativeBounds index +
            coefficients.normalWeightBounds index * (1 + tangentialConstant)) * bound := by
        apply Finset.sum_le_sum
        intro index _
        calc
          _ ≤ coefficients.normalDerivativeBounds index * bound +
              coefficients.normalWeightBounds index * ((1 + tangentialConstant) * bound) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (htermsBound index)
                (coefficients.normalDerivativeBounds_nonneg index))
              (mul_le_mul_of_nonneg_left (hknownDerivativeBound index)
                (coefficients.normalWeightBounds_nonneg index))
          _ = _ := by ring
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hnormalFinal : ‖normalThird‖ ≤ normalConstant * bound := by
    calc
      ‖normalThird‖ ≤ coefficients.ellipticity⁻¹ *
          (∑ index : NormalRecoveryTerm (0 : SpatialIndex),
            (coefficients.normalDerivativeBounds index * ‖terms index‖ +
              coefficients.normalWeightBounds index * ‖normalDerivatives index‖)) +
          coefficients.normalBound / coefficients.ellipticity * ‖hessianUpper 0 0‖ := hnormalNorm
      _ ≤ coefficients.ellipticity⁻¹ *
          ((∑ index : NormalRecoveryTerm (0 : SpatialIndex),
            (coefficients.normalDerivativeBounds index +
              coefficients.normalWeightBounds index * (1 + tangentialConstant))) * bound) +
          coefficients.normalBound / coefficients.ellipticity * bound :=
        add_le_add
          (mul_le_mul_of_nonneg_left hsumBound (inv_nonneg.mpr coefficients.ellipticity_pos.le))
          (mul_le_mul_of_nonneg_left
            ((hrestrictNorm (hessian 0 0)).trans (hhessianBound 0 0))
            (div_nonneg coefficients.normalBound_nonneg coefficients.ellipticity_pos.le))
      _ = normalConstant * bound := by dsimp [normalConstant]; ring
  have hall (first second direction : SpatialIndex) : ∃ derivative : L2D upper,
      HasWeakDerivOn upper direction (hessianUpper first second) derivative ∧
      ‖derivative‖ ≤ (tangentialConstant + normalConstant) * bound := by
    by_cases hdirection : direction = 0
    · subst direction
      by_cases hpair : (first, second) = (0, 0)
      · have hfirst : first = 0 := congrArg Prod.fst hpair
        have hsecond : second = 0 := congrArg Prod.snd hpair
        subst first
        subst second
        exact ⟨normalThird, hnormalThird,
          hnormalFinal.trans (by nlinarith [mul_nonneg htangentialNonnegative hbound])⟩
      · exact ⟨normalMixed first second hpair, hnormalMixedWeak first second hpair,
          (hnormalMixedNorm first second hpair).trans
            (by nlinarith [mul_nonneg hnormalNonnegative hbound])⟩
    · exact ⟨mixed direction hdirection first second, hmixedDirection direction hdirection first second,
        (hmixedNorm direction hdirection first second).trans
          (by nlinarith [mul_nonneg hnormalNonnegative hbound])⟩
  choose third hthird hthirdBound using hall
  refine ⟨third, ?_, hthirdBound⟩
  intro first second test htest hsupport hsubset direction
  exact hthird first second direction test htest hsupport hsubset

theorem exists_uniform_boundary_third_derivatives
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (base : SpatialPoint) (hbase : base 0 = 0) {radius middleRadius outerRadius : ℝ}
    (hradius : 0 ≤ radius) (hinner : radius < middleRadius) (houter : middleRadius < outerRadius)
    (coefficients : BoundaryThirdDerivativeCoefficients operator base radius middleRadius) :
    ∃ constant ≥ (0 : ℝ), ∀ (function source : L2D (ball base outerRadius))
      (gradient sourceGradient : SpatialIndex → L2D (ball base outerRadius))
      (bound : ℝ), 0 ≤ bound →
      (∀ index, HasWeakDerivOn (ball base outerRadius) index function (gradient index)) →
      (∀ index, HasWeakDerivOn (ball base outerRadius) index source (sourceGradient index)) →
      LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c source function
        (fun index => gradient index) →
      ‖source‖ + ‖function‖ ≤ bound →
      (∀ index, ‖gradient index‖ ≤ bound) →
      (∀ index, ‖sourceGradient index‖ ≤ bound) →
      ∃ hessian : SpatialIndex → SpatialIndex → L2D (openUpperHalfBall 0 base radius),
        ∃ third : SpatialIndex → SpatialIndex → SpatialIndex → L2D (openUpperHalfBall 0 base radius),
          (∀ first second, HasWeakDerivOn (openUpperHalfBall 0 base radius) first
            (restrictL2 (Ω := openUpperHalfBall 0 base radius)
              (extendL2 isOpen_ball.measurableSet (gradient second))) (hessian first second)) ∧
          (∀ first second, HasWeakGradOn (openUpperHalfBall 0 base radius) (hessian first second)
            (fun direction => (third first second direction : SpatialPoint → ℝ))) ∧
          (∀ first second, ‖hessian first second‖ ≤ constant * bound) ∧
          (∀ first second direction, ‖third first second direction‖ ≤ constant * bound) := by
  classical
  have hcompactOuter : closedBall base middleRadius ⊆ ball base outerRadius := closedBall_subset_ball houter
  have hmiddleOuter : ball base middleRadius ⊆ ball base outerRadius := ball_subset_ball houter.le
  have hmiddleCompact : ball base middleRadius ⊆ closedBall base middleRadius := ball_subset_closedBall
  have hcompactMeasurable := (isCompact_closedBall base middleRadius).isClosed.measurableSet
  have hupperOpen := isOpen_openUpperHalfBall (0 : SpatialIndex) base radius
  have hupperMiddle : openUpperHalfBall (0 : SpatialIndex) base radius ⊆ ball base middleRadius :=
    inter_subset_left.trans (ball_subset_ball hinner.le)
  obtain ⟨h2Constant, h2Nonnegative, h2Estimate⟩ :=
    interior_H2_estimate_W12_of_isLipCoeff (n := 2) operator isOpen_ball hoperator
      (isCompact_closedBall base middleRadius) hcompactOuter
  obtain ⟨h3Constant, h3Nonnegative, h3Estimate⟩ :=
    exists_uniform_boundary_third_derivatives_of_H2 operator hoperator htransport hzeroth
      base hbase hradius hinner coefficients
  refine ⟨(1 + h3Constant) * (1 + h2Constant), by positivity, ?_⟩
  intro function source gradient sourceGradient bound hbound hgradient hsourceGradient hsolution
    hvalueBound hgradientBound hsourceGradientBound
  let U : H1amb (ball base outerRadius) := WithLp.toLp 2 (Fin.cons function gradient)
  have hweakGradient : HasWeakGradOn (ball base outerRadius) function (fun index => gradient index) := by
    intro test htest hsupport hsubset index
    exact hgradient index test htest hsupport hsubset
  have hpackage := isLocalWeakSolution_of_localWeakSol operator (Lp.memLp function)
    (fun index => Lp.memLp (gradient index)) (Lp.memLp source) hweakGradient hsolution
  have hsame (value : L2D (ball base outerRadius)) : (Lp.memLp value).toLp value = value :=
    Lp.ext (Lp.memLp value).coeFn_toLp
  have hlocal : IsLocalWeakSolution operator (ball base outerRadius) U source := by
    simpa only [hsame] using hpackage
  have h2 (first second : SpatialIndex) : ∃ value : L2D (closedBall base middleRadius),
      HasWeakDerivOn (closedBall base middleRadius) first
        (restrictL2 (Ω := closedBall base middleRadius)
          (extendL2 isOpen_ball.measurableSet (gradient second))) value ∧
      ‖value‖ ≤ h2Constant * bound := by
    obtain ⟨value, hweak, hnorm⟩ := h2Estimate U source hlocal first second
    have hcomponent : U second.succ = gradient second := rfl
    have hzero : U 0 = function := rfl
    refine ⟨value, ?_, ?_⟩
    · simpa only [hcomponent] using hweak
    · have hvalueNorm : ‖value‖ ≤ h2Constant * (‖source‖ + ‖function‖) := by
        simpa only [hzero] using hnorm
      exact hvalueNorm.trans (mul_le_mul_of_nonneg_left hvalueBound h2Nonnegative)
  choose hessianCompact hhessianCompact hhessianCompactBound using h2
  let restrictMiddle : L2D (ball base outerRadius) → L2D (ball base middleRadius) :=
    fun value => restrictL2 (Ω := ball base middleRadius) (extendL2 isOpen_ball.measurableSet value)
  let hessianMiddle : SpatialIndex → SpatialIndex → L2D (ball base middleRadius) :=
    fun first second => restrictL2 (Ω := ball base middleRadius)
      (extendL2 hcompactMeasurable (hessianCompact first second))
  have hmiddleGradient (index : SpatialIndex) : HasWeakDerivOn (ball base middleRadius) index
      (restrictMiddle function) (restrictMiddle (gradient index)) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet
      hmiddleOuter index (hgradient index)
  have hmiddleSourceGradient (index : SpatialIndex) : HasWeakDerivOn (ball base middleRadius) index
      (restrictMiddle source) (restrictMiddle (sourceGradient index)) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet
      hmiddleOuter index (hsourceGradient index)
  have hmiddleHessian (first second : SpatialIndex) : HasWeakDerivOn (ball base middleRadius) first
      (restrictMiddle (gradient second)) (hessianMiddle first second) := by
    have h := hasWeakDerivOn_restrictL2 hcompactMeasurable isOpen_ball.measurableSet
      hmiddleCompact first (hhessianCompact first second)
    change HasWeakDerivOn (ball base middleRadius) first
      (restrictL2 (Ω := ball base middleRadius) (extendL2 hcompactMeasurable
        (restrictL2 (Ω := closedBall base middleRadius)
          (extendL2 isOpen_ball.measurableSet (gradient second))))) (hessianMiddle first second) at h
    rw [restrictL2_extendL2_trans isOpen_ball.measurableSet hcompactMeasurable
      isOpen_ball.measurableSet hmiddleCompact hcompactOuter] at h
    exact h
  have hmiddleSolution : LocalWeakSol (ball base middleRadius) operator.a operator.b operator.c
      (restrictMiddle source) (restrictMiddle function) (fun index => restrictMiddle (gradient index)) :=
    localWeakSol_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet hmiddleOuter
      operator function source gradient hsolution
  let middleBound : ℝ := (1 + h2Constant) * bound
  have hmiddleBound : 0 ≤ middleBound := mul_nonneg (by positivity) hbound
  have hboundMiddle : bound ≤ middleBound := by dsimp [middleBound]; nlinarith
  have hmiddleNorm (value : L2D (ball base outerRadius)) (hvalue : ‖value‖ ≤ bound) :
      ‖restrictMiddle value‖ ≤ middleBound :=
    ((norm_restrictL2_extendL2_le isOpen_ball.measurableSet value).trans hvalue).trans hboundMiddle
  have hmiddleHessianBound (first second : SpatialIndex) : ‖hessianMiddle first second‖ ≤ middleBound :=
    ((norm_restrictL2_extendL2_le hcompactMeasurable (hessianCompact first second)).trans
      (hhessianCompactBound first second)).trans (by dsimp [middleBound]; nlinarith)
  have hsourceBound : ‖source‖ ≤ bound := le_trans (le_add_of_nonneg_right (norm_nonneg function)) hvalueBound
  obtain ⟨third, hthird, hthirdBound⟩ := h3Estimate (restrictMiddle function) (restrictMiddle source)
    (fun index => restrictMiddle (gradient index)) hessianMiddle
    (fun index => restrictMiddle (sourceGradient index)) middleBound hmiddleBound
    hmiddleGradient hmiddleHessian hmiddleSourceGradient hmiddleSolution
    (hmiddleNorm source hsourceBound) (fun index => hmiddleNorm _ (hgradientBound index))
    hmiddleHessianBound (fun index => hmiddleNorm _ (hsourceGradientBound index))
  let hessianUpper : SpatialIndex → SpatialIndex → L2D (openUpperHalfBall 0 base radius) :=
    fun first second => restrictL2 (Ω := openUpperHalfBall 0 base radius)
      (extendL2 isOpen_ball.measurableSet (hessianMiddle first second))
  refine ⟨hessianUpper, third, ?_, hthird, ?_, ?_⟩
  · intro first second
    have h := hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet hupperOpen.measurableSet
      hupperMiddle first (hmiddleHessian first second)
    change HasWeakDerivOn (openUpperHalfBall 0 base radius) first
      (restrictL2 (Ω := openUpperHalfBall 0 base radius) (extendL2 isOpen_ball.measurableSet
        (restrictL2 (Ω := ball base middleRadius)
          (extendL2 isOpen_ball.measurableSet (gradient second))))) (hessianUpper first second) at h
    rw [restrictL2_extendL2_trans isOpen_ball.measurableSet isOpen_ball.measurableSet
      hupperOpen.measurableSet hupperMiddle hmiddleOuter] at h
    exact h
  · intro first second
    calc
      ‖hessianUpper first second‖ ≤ ‖hessianMiddle first second‖ :=
        norm_restrictL2_extendL2_le isOpen_ball.measurableSet (hessianMiddle first second)
      _ ≤ middleBound := hmiddleHessianBound first second
      _ ≤ (1 + h3Constant) * (1 + h2Constant) * bound := by
        dsimp [middleBound]
        nlinarith [mul_nonneg h3Nonnegative hmiddleBound]
  · intro first second direction
    exact (hthirdBound first second direction).trans (by
      dsimp [middleBound] at hmiddleBound ⊢
      nlinarith [hmiddleBound])

end JSPPenrose.BoundaryH3
