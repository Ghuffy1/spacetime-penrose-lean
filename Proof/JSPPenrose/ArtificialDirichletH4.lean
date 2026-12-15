module

public import JSPPenrose.ArtificialDirichletH3
public import JSPPenrose.SecondTangentialEquationAssembly

/-!
Second tangential differentiation of the odd reflected equation uses
only the two corresponding upper-side source derivatives. The resulting
full-ball equations and one-sided normal recovery give upper H4 once
the upper source has genuine H2 data.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff ENNReal NNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection JSPPenrose.BoundaryH3 JSPPenrose.BoundaryH4

theorem exists_two_odd_tangential_derivatives
    (normal : SpatialIndex) (radius : ℝ)
    (source : L2D (openUpperHalfBall normal (0 : SpatialPoint) radius))
    (sourceFirst : SpatialIndex → L2D (openUpperHalfBall normal (0 : SpatialPoint) radius))
    (sourceSecond : SpatialIndex → SpatialIndex → L2D (openUpperHalfBall normal (0 : SpatialPoint) radius))
    (hfirst : ∀ direction, HasWeakDerivOn (openUpperHalfBall normal (0 : SpatialPoint) radius)
      direction source (sourceFirst direction))
    (hsecond : ∀ first second, HasWeakDerivOn (openUpperHalfBall normal (0 : SpatialPoint) radius)
      second (sourceFirst first) (sourceSecond first second))
    (extendedSource : L2D (ball (0 : SpatialPoint) radius))
    (hsource : (extendedSource : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
      signedExtension normal (-1)
        (extendL2 (isOpen_openUpperHalfBall normal (0 : SpatialPoint) radius).measurableSet source)) :
    ∃ firstClass : SpatialIndex → L2D (ball (0 : SpatialPoint) radius),
      (∀ first, first ≠ normal →
        HasWeakDerivOn (ball (0 : SpatialPoint) radius) first extendedSource (firstClass first)) ∧
      ∀ first second, first ≠ normal → second ≠ normal →
        ∃ secondClass : L2D (ball (0 : SpatialPoint) radius),
          HasWeakDerivOn (ball (0 : SpatialPoint) radius) second (firstClass first) secondClass := by
  classical
  have hfirstExists (first : SpatialIndex) : ∃ value : L2D (ball (0 : SpatialPoint) radius),
      (value : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
        signedExtension normal (-1)
          (extendL2 (isOpen_openUpperHalfBall normal (0 : SpatialPoint) radius).measurableSet
            (sourceFirst first)) ∧
      (first ≠ normal → HasWeakDerivOn (ball (0 : SpatialPoint) radius) first extendedSource value) := by
    by_cases hnormal : first = normal
    · have hmeasurable := (isOpen_openUpperHalfBall normal (0 : SpatialPoint) radius).measurableSet
      have hlp : MemLp (signedExtension normal (-1) (extendL2 hmeasurable (sourceFirst first))) 2
          (volume.restrict (ball (0 : SpatialPoint) radius)) :=
        ((oddScalar_memLp normal (Lp.memLp (extendL2 hmeasurable (sourceFirst first)))).ae_eq
          (oddScalar_zeroExtension_signed_ae hmeasurable normal (fun _ hp => hp.2)
            (sourceFirst first))).mono_measure Measure.restrict_le_self
      exact ⟨hlp.toLp _, hlp.coeFn_toLp, fun hne => False.elim (hne hnormal)⟩
    · obtain ⟨value, hweak, hvalue⟩ := exists_tangential_weakDerivative_of_odd_source
        normal first hnormal radius source (sourceFirst first) (hfirst first) extendedSource hsource
      exact ⟨value, hvalue, fun _ => hweak⟩
  choose firstClass hfirstRep hfirstWeak using hfirstExists
  refine ⟨firstClass, hfirstWeak, ?_⟩
  intro first second _hfirst hsecondTangent
  obtain ⟨value, hweak, _hvalue⟩ := exists_tangential_weakDerivative_of_odd_source
    normal second hsecondTangent radius (sourceFirst first) (sourceSecond first second)
      (hsecond first second) (firstClass first) (hfirstRep first)
  exact ⟨value, hweak⟩

theorem exists_mixed_third_classes_of_tangential_derivative
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    {radius outerRadius : ℝ} (hradii : radius < outerRadius) (tangent : SpatialIndex)
    (coefficients : TwiceTangentialCoefficientData operator.toEllipticCoeff
      (0 : SpatialIndex) tangent (0 : SpatialPoint) outerRadius)
    (function source sourceDerivative : L2D (ball (0 : SpatialPoint) outerRadius))
    (gradient : SpatialIndex → L2D (ball (0 : SpatialPoint) outerRadius))
    (hessian : SpatialIndex → SpatialIndex → L2D (ball (0 : SpatialPoint) outerRadius))
    (hgradient : ∀ direction, HasWeakDerivOn (ball (0 : SpatialPoint) outerRadius)
      direction function (gradient direction))
    (hhessian : ∀ first second, HasWeakDerivOn (ball (0 : SpatialPoint) outerRadius)
      first (gradient second) (hessian first second))
    (hsource : HasWeakDerivOn (ball (0 : SpatialPoint) outerRadius) tangent source sourceDerivative)
    (hsolution : LocalWeakSol (ball (0 : SpatialPoint) outerRadius) operator.a operator.b operator.c
      source function (fun direction => gradient direction)) :
    ∃ third : SpatialIndex → SpatialIndex → L2D (ball (0 : SpatialPoint) radius),
      ∀ first last,
        HasWeakDerivAlong volume (EuclideanSpace.single last 1) (ball (0 : SpatialPoint) radius)
          (hessian first tangent : SpatialPoint → ℝ) (third first last : SpatialPoint → ℝ) ∧
        HasWeakDerivAlong volume (EuclideanSpace.single tangent 1) (ball (0 : SpatialPoint) radius)
          (hessian first last : SpatialPoint → ℝ) (third first last : SpatialPoint → ℝ) := by
  classical
  obtain ⟨_constant, _hconstant, hestimate⟩ := exists_directional_third_weak_derivatives_on_compact
    operator hoperator htransport hzeroth isOpen_ball (isCompact_closedBall (0 : SpatialPoint) radius)
    (closedBall_subset_ball hradii) coefficients.firstBound coefficients.firstDerivativeBound
  have hexists (first last : SpatialIndex) : ∃ derivative : L2D (closedBall (0 : SpatialPoint) radius),
      HasWeakDerivOn (closedBall (0 : SpatialPoint) radius) last
        (restrictL2 (Ω := closedBall (0 : SpatialPoint) radius)
          (extendL2 isOpen_ball.measurableSet (hessian first tangent))) derivative := by
    obtain ⟨derivative, hderivative, _hbound⟩ := hestimate tangent coefficients.first
      (fun row column => partialD column (coefficients.first row column))
      coefficients.first_eq (fun row column => coefficients.firstPair column row column)
      coefficients.first_bound (fun row column => coefficients.firstDerivative_bound column row column)
      function gradient hessian source sourceDerivative hgradient hhessian hsource hsolution first last
    exact ⟨derivative, hderivative⟩
  choose compactThird hcompactThird using hexists
  let third (first last : SpatialIndex) : L2D (ball (0 : SpatialPoint) radius) :=
    restrictL2 (Ω := ball (0 : SpatialPoint) radius)
      (extendL2 isClosed_closedBall.measurableSet (compactThird first last))
  have hthirdRep (first last : SpatialIndex) : (third first last : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)] compactThird first last :=
    coeFn_restrictL2_extendL2_of_subset isClosed_closedBall.measurableSet isOpen_ball.measurableSet
      ball_subset_closedBall (compactThird first last)
  have hhessianRep (first last : SpatialIndex) :
      (restrictL2 (Ω := closedBall (0 : SpatialPoint) radius)
        (extendL2 isOpen_ball.measurableSet (hessian first last)) : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)] hessian first last :=
    ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isClosed_closedBall.measurableSet
        (closedBall_subset_ball hradii) _)
  have hsymmetry := weak_hessian_symmetric_on_open isOpen_ball function gradient hessian hgradient hhessian
  refine ⟨third, ?_⟩
  intro first last
  have hlast : HasWeakDerivAlong volume (EuclideanSpace.single last 1) (ball (0 : SpatialPoint) radius)
      (hessian first tangent : SpatialPoint → ℝ) (third first last : SpatialPoint → ℝ) := by
    have h := weakDerivativeOn_restrict_of_ae_eq ball_subset_closedBall last
      (hhessianRep first tangent) (hcompactThird first last)
    intro test htest hsupport hsubset
    have hright := integral_congr_ae ((hthirdRep first last).mono fun point hpoint =>
      congrArg (fun value : ℝ => value * test point) hpoint)
    rw [hright]
    exact h test htest hsupport hsubset
  have htangent : HasWeakDerivAlong volume (EuclideanSpace.single tangent 1) (ball (0 : SpatialPoint) radius)
      (gradient first : SpatialPoint → ℝ) (hessian first tangent : SpatialPoint → ℝ) := by
    have h := weakDerivativeOn_restrict_of_ae_eq (ball_subset_ball hradii.le) tangent
      (Filter.EventuallyEq.rfl : (gradient first : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)] gradient first) (hhessian tangent first)
    simpa only [hsymmetry tangent first] using h
  have hlastGradient : HasWeakDerivAlong volume (EuclideanSpace.single last 1) (ball (0 : SpatialPoint) radius)
      (gradient first : SpatialPoint → ℝ) (hessian first last : SpatialPoint → ℝ) := by
    have h := weakDerivativeOn_restrict_of_ae_eq (ball_subset_ball hradii.le) last
      (Filter.EventuallyEq.rfl : (gradient first : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)] gradient first) (hhessian last first)
    simpa only [hsymmetry last first] using h
  exact ⟨hlast, hasWeakDerivAlong_commute_of_second tangent last htangent hlastGradient hlast⟩

theorem exists_second_equations_of_odd_source_and_upper_H3
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    {radius middleRadius h2Radius outerRadius : ℝ}
    (hradius : 0 < radius) (hmiddle : radius < middleRadius)
    (hh2 : middleRadius < h2Radius) (houter : h2Radius < outerRadius)
    (matrix : TensorField)
    (hregular : ∀ row column, ∀ point ∈ closedBall (0 : SpatialPoint) h2Radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 3 (fun other => matrix other row column) (closedUpperHalfSpace 0) point)
    (hmixed : ∀ row column, ¬(row = (0 : SpatialIndex) ↔ column = 0) →
      ∀ point ∈ ball (0 : SpatialPoint) outerRadius, point 0 = 0 → matrix point row column = 0)
    (hop : ∀ point ∈ ball (0 : SpatialPoint) h2Radius, operator.a point = reflectedMatrix 0 matrix point)
    (upperSource : L2D (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius))
    (sourceFirst : SpatialIndex → L2D (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius))
    (sourceSecond : SpatialIndex → SpatialIndex → L2D (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius))
    (hsourceFirst : ∀ direction, HasWeakDerivOn (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius)
      direction upperSource (sourceFirst direction))
    (hsourceSecond : ∀ first second, HasWeakDerivOn (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius)
      second (sourceFirst first) (sourceSecond first second))
    (function source : L2D (ball (0 : SpatialPoint) outerRadius))
    (gradient : SpatialIndex → L2D (ball (0 : SpatialPoint) outerRadius))
    (hsourceRep : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) outerRadius)]
      signedExtension 0 (-1)
        (extendL2 (isOpen_openUpperHalfBall 0 (0 : SpatialPoint) outerRadius).measurableSet upperSource))
    (hgradient : ∀ index, HasWeakDerivOn (ball (0 : SpatialPoint) outerRadius) index function (gradient index))
    (hsolution : LocalWeakSol (ball (0 : SpatialPoint) outerRadius) operator.a operator.b operator.c
      source function (fun index => gradient index))
    (upperGradient : SpatialIndex → L2D (openUpperHalfBall 0 (0 : SpatialPoint) radius))
    (upperHessian : SpatialIndex → SpatialIndex → L2D (openUpperHalfBall 0 (0 : SpatialPoint) radius))
    (upperThird : SpatialIndex → SpatialIndex → SpatialIndex → L2D (openUpperHalfBall 0 (0 : SpatialPoint) radius))
    (hupperGradientRep : ∀ index, (gradient index : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)] upperGradient index)
    (hupperHessian : ∀ first second, HasWeakDerivOn (openUpperHalfBall 0 (0 : SpatialPoint) radius)
      first (upperGradient second) (upperHessian first second))
    (hupperThird : ∀ direction first second, HasWeakDerivOn (openUpperHalfBall 0 (0 : SpatialPoint) radius)
      direction (upperHessian first second) (upperThird direction first second)) :
    ∀ first second, first ≠ (0 : SpatialIndex) → second ≠ 0 →
      ∃ secondPartial : L2D (ball (0 : SpatialPoint) middleRadius),
        ∃ secondGradient : SpatialIndex → L2D (ball (0 : SpatialPoint) middleRadius),
          ∃ secondSource : L2D (ball (0 : SpatialPoint) middleRadius),
            IsLocalWeakSolution operator (ball (0 : SpatialPoint) middleRadius)
              (WithLp.toLp 2 (Fin.cons secondPartial secondGradient) : H1amb (ball (0 : SpatialPoint) middleRadius))
              secondSource ∧
            ∀ direction, (secondGradient direction : SpatialPoint → ℝ)
              =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)]
                upperThird direction second first := by
  classical
  let outer := ball (0 : SpatialPoint) outerRadius
  let middle := ball (0 : SpatialPoint) middleRadius
  let h2 := ball (0 : SpatialPoint) h2Radius
  let upper := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) radius
  let upperH2 := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) h2Radius
  let upperOuter := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) outerRadius
  have hh2positive : 0 < h2Radius := (hradius.trans hmiddle).trans hh2
  have hmiddlepositive : 0 < middleRadius := hradius.trans hmiddle
  have h2Outer : h2 ⊆ outer := ball_subset_ball houter.le
  have hmiddleH2 : middle ⊆ h2 := ball_subset_ball hh2.le
  have hupperMiddle : upper ⊆ middle := inter_subset_left.trans (ball_subset_ball hmiddle.le)
  have hupperH2 : upper ⊆ h2 := hupperMiddle.trans hmiddleH2
  let solution : H1amb outer := WithLp.toLp 2 (Fin.cons function gradient)
  have hweakGradient : HasWeakGradOn outer function (fun index => gradient index) := by
    intro test htest hsupport hsubset direction
    exact hgradient direction test htest hsupport hsubset
  have hpackage := isLocalWeakSolution_of_localWeakSol operator (Lp.memLp function)
    (fun index => Lp.memLp (gradient index)) (Lp.memLp source) hweakGradient hsolution
  have hclass (value : L2D outer) : (Lp.memLp value).toLp value = value :=
    Lp.ext (Lp.memLp value).coeFn_toLp
  have hlocal : IsLocalWeakSolution operator outer solution source := by
    simpa only [hclass] using hpackage
  let restrictH2 := BoundaryHigherRegularity.restrictBall (0 : SpatialPoint) outerRadius h2Radius
  obtain ⟨hessianH2, hhessianH2, hsolutionH2Packaged, _hregularH2⟩ :=
    BoundaryHigherRegularity.exists_inner_ball_H2 operator hoperator (0 : SpatialPoint) houter
      solution source hlocal
  have hgradientH2 (index : SpatialIndex) : HasWeakDerivOn h2 index
      (restrictH2 function) (restrictH2 (gradient index)) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet h2Outer index (hgradient index)
  have hsolutionH2 : LocalWeakSol h2 operator.a operator.b operator.c
      (restrictH2 source) (restrictH2 function) (fun index => restrictH2 (gradient index)) :=
    localWeakSol_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet h2Outer
      operator function source gradient hsolution
  have hupperH2Measurable : MeasurableSet upperH2 := (isOpen_openUpperHalfBall 0 0 h2Radius).measurableSet
  have hupperOuterMeasurable : MeasurableSet upperOuter :=
    (isOpen_openUpperHalfBall 0 0 outerRadius).measurableSet
  have hupperH2Outer : upperH2 ⊆ upperOuter := inter_subset_inter_left _ h2Outer
  let restrictUpperH2 := fun value : L2D upperOuter =>
    restrictL2 (Ω := upperH2) (extendL2 hupperOuterMeasurable value)
  have hsourceFirstUpperH2 (direction : SpatialIndex) : HasWeakDerivOn upperH2 direction
      (restrictUpperH2 upperSource) (restrictUpperH2 (sourceFirst direction)) :=
    hasWeakDerivOn_restrictL2 hupperOuterMeasurable hupperH2Measurable hupperH2Outer
      direction (hsourceFirst direction)
  have hsourceSecondUpperH2 (first second : SpatialIndex) : HasWeakDerivOn upperH2 second
      (restrictUpperH2 (sourceFirst first)) (restrictUpperH2 (sourceSecond first second)) :=
    hasWeakDerivOn_restrictL2 hupperOuterMeasurable hupperH2Measurable hupperH2Outer
      second (hsourceSecond first second)
  have hsourceH2Rep : (restrictH2 source : SpatialPoint → ℝ) =ᵐ[volume.restrict h2]
      signedExtension 0 (-1) (extendL2 hupperH2Measurable (restrictUpperH2 upperSource)) :=
    restricted_odd_source_representation 0 houter.le upperSource source hsourceRep
  obtain ⟨sourceFirstH2, hsourceFirstH2, hsourceSecondH2⟩ :=
    exists_two_odd_tangential_derivatives 0 h2Radius (restrictUpperH2 upperSource)
      (fun index => restrictUpperH2 (sourceFirst index))
      (fun first second => restrictUpperH2 (sourceSecond first second))
      hsourceFirstUpperH2 hsourceSecondUpperH2 (restrictH2 source) hsourceH2Rep
  have hcoefficients (direction : {index : SpatialIndex // index ≠ 0}) :
      Nonempty (TwiceTangentialCoefficientData operator.toEllipticCoeff 0 direction.val 0 h2Radius) :=
    exists_twiceTangentialCoefficientData operator.toEllipticCoeff 0 direction.val direction.property
      0 (by simp) h2Radius outerRadius hh2positive.le houter matrix hregular hmixed hop
  let coefficients (direction : {index : SpatialIndex // index ≠ 0}) := Classical.choice (hcoefficients direction)
  let restrictMiddle := BoundaryHigherRegularity.restrictBall (0 : SpatialPoint) h2Radius middleRadius
  let hessianMiddle := fun first second : SpatialIndex => restrictMiddle (hessianH2 first second)
  have hgradientMiddle (index : SpatialIndex) : HasWeakDerivOn middle index
      (restrictMiddle (restrictH2 function)) (restrictMiddle (restrictH2 (gradient index))) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet hmiddleH2 index
      (hgradientH2 index)
  have hhessianMiddle (first second : SpatialIndex) : HasWeakDerivOn middle first
      (restrictMiddle (restrictH2 (gradient second))) (hessianMiddle first second) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet hmiddleH2 first
      (hhessianH2 first second)
  have hsolutionMiddle : LocalWeakSol middle operator.a operator.b operator.c
      (restrictMiddle (restrictH2 source)) (restrictMiddle (restrictH2 function))
      (fun index => restrictMiddle (restrictH2 (gradient index))) :=
    localWeakSol_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet hmiddleH2
      operator (restrictH2 function) (restrictH2 source) (fun index => restrictH2 (gradient index)) hsolutionH2
  have hgradientH2Rep (index : SpatialIndex) : (restrictH2 (gradient index) : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] upperGradient index :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hupperH2
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
        h2Outer (gradient index))) (hupperGradientRep index)
  have hhessianH2Rep (first second : SpatialIndex) : (hessianH2 first second : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] upperHessian first second :=
    derivative_class_eq_on_open_of_representations isOpen_ball.measurableSet
      (isOpen_openUpperHalfBall 0 0 radius) hupperH2 first (hgradientH2Rep second)
      (hhessianH2 first second) (hupperHessian first second)
  have hhessianMiddleRep (first second : SpatialIndex) : (hessianMiddle first second : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] upperHessian first second :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hupperMiddle
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
        hmiddleH2 (hessianH2 first second))) (hhessianH2Rep first second)
  intro first second hfirstTangent hsecondTangent
  obtain ⟨firstThird, hfirstThird⟩ := exists_mixed_third_classes_of_tangential_derivative
    operator hoperator htransport hzeroth hh2 first (coefficients ⟨first, hfirstTangent⟩)
    (restrictH2 function) (restrictH2 source) (sourceFirstH2 first)
    (fun index => restrictH2 (gradient index)) hessianH2 hgradientH2 hhessianH2
    (hsourceFirstH2 first hfirstTangent) hsolutionH2
  obtain ⟨secondThird, hsecondThird⟩ := exists_mixed_third_classes_of_tangential_derivative
    operator hoperator htransport hzeroth hh2 second (coefficients ⟨second, hsecondTangent⟩)
    (restrictH2 function) (restrictH2 source) (sourceFirstH2 second)
    (fun index => restrictH2 (gradient index)) hessianH2 hgradientH2 hhessianH2
    (hsourceFirstH2 second hsecondTangent) hsolutionH2
  let firstHessian := fun row column : SpatialIndex => firstThird column row
  let directionalThird := fun column row : SpatialIndex => secondThird column row
  have hfirstHessian (row column : SpatialIndex) : HasWeakDerivOn middle row
      (hessianMiddle column first) (firstHessian row column) :=
    weakDerivOn_of_hasWeakDerivAlong (Subset.rfl : middle ⊆ middle) row
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
        hmiddleH2 (hessianH2 column first)) Filter.EventuallyEq.rfl (hfirstThird column row).1
  have hdirectionalThird (row column : SpatialIndex) : HasWeakDerivOn middle second
      (hessianMiddle column row) (directionalThird column row) :=
    weakDerivOn_of_hasWeakDerivAlong (Subset.rfl : middle ⊆ middle) second
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
        hmiddleH2 (hessianH2 column row)) Filter.EventuallyEq.rfl (hsecondThird column row).2
  obtain ⟨sourceSecondH2, hsecondSource⟩ := hsourceSecondH2 first second hfirstTangent hsecondTangent
  have hsourceFirstMiddle : HasWeakDerivOn middle first
      (restrictMiddle (restrictH2 source)) (restrictMiddle (sourceFirstH2 first)) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet hmiddleH2 first
      (hsourceFirstH2 first hfirstTangent)
  have hsourceSecondMiddle : HasWeakDerivOn middle second
      (restrictMiddle (sourceFirstH2 first)) (restrictMiddle sourceSecondH2) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet hmiddleH2 second hsecondSource
  have hregularMiddle (row column : SpatialIndex) (point : SpatialPoint)
      (hpoint : point ∈ closedBall (0 : SpatialPoint) middleRadius ∩ closedUpperHalfSpace 0) :=
    hregular row column point ⟨closedBall_subset_closedBall hh2.le hpoint.1, hpoint.2⟩
  obtain ⟨secondSource, hsecondSolution⟩ := exists_second_tangential_equation_of_oneSided_C3
    operator hoperator htransport hzeroth 0 first second hfirstTangent hsecondTangent 0 (by simp)
      middleRadius outerRadius hmiddlepositive.le (hh2.trans houter) matrix hregularMiddle hmixed
      (fun point hpoint => hop point (hmiddleH2 hpoint))
      (restrictMiddle (restrictH2 function)) (restrictMiddle (restrictH2 source))
      (restrictMiddle (sourceFirstH2 first)) (restrictMiddle sourceSecondH2)
      (fun index => restrictMiddle (restrictH2 (gradient index))) hessianMiddle directionalThird firstHessian
      hgradientMiddle hhessianMiddle hdirectionalThird hfirstHessian hsourceFirstMiddle hsourceSecondMiddle
      hsolutionMiddle
  exact ⟨hessianMiddle second first, (fun direction => firstHessian direction second), secondSource,
    hsecondSolution, second_tangential_gradient_agrees_with_upper_H3 0 0 radius middleRadius hmiddle
      first second hessianMiddle firstHessian upperHessian upperThird hhessianMiddleRep hfirstHessian hupperThird⟩

theorem odd_reflection_upper_H4_of_H01
    {radius middleRadius h2Radius outerRadius : ℝ} (hradius : 0 < radius)
    (hmiddle : radius < middleRadius) (hh2 : middleRadius < h2Radius) (houter : h2Radius < outerRadius)
    (matrix : TensorField) (operator : FullEllipticOp 3)
    (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (hprincipal : operator.a = reflectedMatrix 0 matrix)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (hregular : ∀ row column, ∀ point ∈ closedBall (0 : SpatialPoint) h2Radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 3 (fun other => matrix other row column) (closedUpperHalfSpace 0) point)
    (hmixed : ∀ row column, ¬(row = (0 : SpatialIndex) ↔ column = 0) →
      ∀ point ∈ ball (0 : SpatialPoint) outerRadius, point 0 = 0 → matrix point row column = 0)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hpositive : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      ellipticity ≤ matrix point 0 0)
    (graph : H1amb (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius))
    (hgraph : graph ∈ H01 (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius))
    (source : L2D (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius))
    (sourceRegularity : HasIteratedWeakDerivOn (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius) 2 source)
    (hlocal : ∀ test : SpatialPoint → ℝ,
      IsTestFn (openUpperHalfBall 0 (0 : SpatialPoint) outerRadius) test →
        (∑ column, ∫ point in openUpperHalfBall 0 (0 : SpatialPoint) outerRadius,
          (∑ row, matrix point row column * graph row.succ point) * partialD column test point) =
          ∫ point in openUpperHalfBall 0 (0 : SpatialPoint) outerRadius, source point * test point) :
    ∃ upperValue : L2D (openUpperHalfBall 0 (0 : SpatialPoint) radius),
      Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall 0 (0 : SpatialPoint) radius) 4 upperValue) ∧
      ((upperValue : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)]
        (graph 0 : SpatialPoint → ℝ)) := by
  classical
  let upper := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) radius
  let outerUpper := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) outerRadius
  have hupperOpen : IsOpen upper := isOpen_openUpperHalfBall 0 0 radius
  have houterUpperMeasurable : MeasurableSet outerUpper :=
    (isOpen_openUpperHalfBall 0 0 outerRadius).measurableSet
  have hradiusOuter : radius < outerRadius := (hmiddle.trans hh2).trans houter
  have hmiddleOuter : middleRadius < outerRadius := hh2.trans houter
  have hupperOuter : upper ⊆ ball (0 : SpatialPoint) outerRadius :=
    inter_subset_left.trans (ball_subset_ball hradiusOuter.le)
  have hupperSubset : upper ⊆ outerUpper := inter_subset_inter_left _ (ball_subset_ball hradiusOuter.le)
  obtain ⟨extension, extendedSource, hsolution, hvalue, _hoddGradient, hsource⟩ :=
    odd_isLocalWeakSolution_of_H01 0 outerRadius matrix operator hprincipal htransport hzeroth
      graph hgraph source hlocal
  obtain ⟨thirdCoefficients⟩ := exists_boundaryThirdDerivativeCoefficients operator hoperator matrix
    (0 : SpatialPoint) (by simp) radius middleRadius outerRadius hradius.le hmiddle hmiddleOuter
    (fun row column point hpoint =>
      (hregular row column point ⟨closedBall_subset_closedBall hh2.le hpoint.1, hpoint.2⟩).of_le
        (by norm_num : (2 : ℕ∞ω) ≤ 3))
    hmixed (fun point _ => congrFun hprincipal point)
  let sourceFirst := fun direction : SpatialIndex => sourceRegularity.D [direction]
  let sourceSecond := fun first second : SpatialIndex => sourceRegularity.D [second, first]
  have hsourceFirst (direction : SpatialIndex) : HasWeakDerivOn outerUpper direction source (sourceFirst direction) :=
    sourceRegularity.hasWeakDerivOn_D_singleton direction
  have hsourceSecond (first second : SpatialIndex) :
      HasWeakDerivOn outerUpper second (sourceFirst first) (sourceSecond first second) :=
    sourceRegularity.D_step second [first] (by simp)
  obtain ⟨upperValue, ⟨h3⟩, h3Rep⟩ := exists_upper_H3_of_odd_solution
    hradius hmiddle hmiddleOuter operator hoperator htransport hzeroth thirdCoefficients
      extension extendedSource hsolution source sourceFirst hsourceFirst hsource
  let upperGradient := fun direction : SpatialIndex => h3.D [direction]
  let upperHessian := fun first second : SpatialIndex => h3.D [first, second]
  let upperThird := fun direction first second : SpatialIndex => h3.D [direction, first, second]
  have hfirst (direction : SpatialIndex) : HasWeakDerivOn upper direction upperValue (upperGradient direction) :=
    h3.hasWeakDerivOn_D_singleton direction
  have hsecond (first second : SpatialIndex) :
      HasWeakDerivOn upper first (upperGradient second) (upperHessian first second) :=
    h3.D_step first [second] (by simp)
  have hthird (direction first second : SpatialIndex) :
      HasWeakDerivOn upper direction (upperHessian first second) (upperThird direction first second) :=
    h3.D_step direction [first, second] (by simp)
  have hgradient (direction : SpatialIndex) : HasWeakDerivOn (ball (0 : SpatialPoint) outerRadius)
      direction (extension 0) (extension direction.succ) :=
    hasWeakDerivOn_of_mem_W12 hsolution.1 direction
  have hgradientRep (direction : SpatialIndex) : (extension direction.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] upperGradient direction :=
    derivative_class_eq_on_open_of_representations isOpen_ball.measurableSet hupperOpen hupperOuter
      direction h3Rep.symm (hgradient direction) (hfirst direction)
  have hplain : LocalWeakSol (ball (0 : SpatialPoint) outerRadius) operator.a operator.b operator.c
      extendedSource (extension 0) (fun direction => extension direction.succ) :=
    (isLocalWeakSolution_iff_localWeakSol operator hsolution.1 Filter.EventuallyEq.rfl
      (fun _ => Filter.EventuallyEq.rfl) Filter.EventuallyEq.rfl).mp hsolution
  have hsecondEquation := exists_second_equations_of_odd_source_and_upper_H3
    operator hoperator htransport hzeroth hradius hmiddle hh2 houter matrix hregular hmixed
      (fun point _ => congrFun hprincipal point) source sourceFirst sourceSecond hsourceFirst hsourceSecond
      (extension 0) extendedSource (fun direction => extension direction.succ) hsource hgradient hplain
      upperGradient upperHessian upperThird hgradientRep hsecond hthird
  let restrictUpper := fun value : L2D (ball (0 : SpatialPoint) outerRadius) =>
    restrictL2 (Ω := upper) (extendL2 isOpen_ball.measurableSet value)
  let localSource := restrictL2 (Ω := upper) (extendL2 houterUpperMeasurable source)
  let localSourceFirst := fun direction : SpatialIndex =>
    restrictL2 (Ω := upper) (extendL2 houterUpperMeasurable (sourceFirst direction))
  let localSourceSecond := fun direction : SpatialIndex =>
    restrictL2 (Ω := upper) (extendL2 houterUpperMeasurable (sourceSecond direction 0))
  have hlocalSourceFirst (direction : SpatialIndex) :
      HasWeakDerivOn upper direction localSource (localSourceFirst direction) :=
    hasWeakDerivOn_restrictL2 houterUpperMeasurable hupperOpen.measurableSet hupperSubset
      direction (hsourceFirst direction)
  have hlocalSourceSecond (direction : SpatialIndex) :
      HasWeakDerivOn upper 0 (localSourceFirst direction) (localSourceSecond direction) :=
    hasWeakDerivOn_restrictL2 houterUpperMeasurable hupperOpen.measurableSet hupperSubset
      0 (hsourceSecond direction 0)
  have hsourceOriginal : (extendedSource : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) outerRadius)]
        signedExtension 0 (-1)
          (extendL2 houterUpperMeasurable source : SpatialPoint → ℝ) := hsource
  have hsourceUpper : (extendedSource : SpatialPoint → ℝ) =ᵐ[volume.restrict upper] localSource := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hupperOuter hsourceOriginal,
      ae_restrict_of_ae (coeFn_extendL2 houterUpperMeasurable source),
      coeFn_restrictL2_extendL2_of_subset houterUpperMeasurable hupperOpen.measurableSet hupperSubset source,
      ae_restrict_mem hupperOpen.measurableSet] with point hs he hr hp
    calc
      (extendedSource : SpatialPoint → ℝ) point =
          signedExtension 0 (-1) (extendL2 houterUpperMeasurable source) point := hs
      _ = (extendL2 houterUpperMeasurable source : SpatialPoint → ℝ) point :=
        signedExtension_of_nonneg 0 (-1) _ (show 0 < point 0 from hp.2).le
      _ = outerUpper.indicator (source : SpatialPoint → ℝ) point := he
      _ = (source : SpatialPoint → ℝ) point := indicator_of_mem (hupperSubset hp) _
      _ = (localSource : SpatialPoint → ℝ) point := hr.symm
  have hrestrictedValue : (restrictUpper (extension 0) : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] upperValue :=
    Filter.EventuallyEq.trans
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet hupperOpen.measurableSet
        hupperOuter (extension 0)) h3Rep.symm
  have hrestrictedSource : (restrictUpper extendedSource : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] localSource :=
    Filter.EventuallyEq.trans
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet hupperOpen.measurableSet
        hupperOuter extendedSource) hsourceUpper
  have hrestrictedGradient (direction : SpatialIndex) : (restrictUpper (extension direction.succ) : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] upperGradient direction :=
    Filter.EventuallyEq.trans
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet hupperOpen.measurableSet
        hupperOuter (extension direction.succ)) (hgradientRep direction)
  have hupperPlain : LocalWeakSol upper operator.a operator.b operator.c
      localSource upperValue (fun direction => upperGradient direction) :=
    JSPPenrose.localWeakSol_congr_representatives operator hrestrictedValue hrestrictedSource hrestrictedGradient
      (localWeakSol_restrictL2 isOpen_ball.measurableSet hupperOpen.measurableSet hupperOuter
        operator (extension 0) extendedSource (fun direction => extension direction.succ) hplain)
  have hupperZero : LocalWeakSol upper operator.a (fun _ _ => 0) (fun _ => 0)
      localSource upperValue (fun direction => upperGradient direction) := by
    simpa only [htransport, hzeroth] using hupperPlain
  have h4 : Nonempty (HasIteratedWeakDerivOn upper 4 upperValue) :=
    exists_iterated_H4_of_reflected_second_equations operator hoperator 0 0 (by simp)
      radius middleRadius hradius.le hmiddle matrix
      (fun row column point hpoint => hregular row column point
        ⟨closedBall_subset_closedBall (hmiddle.trans hh2).le hpoint.1, hpoint.2⟩)
      ellipticity hellipticity hpositive (fun point _ => congrFun hprincipal point)
      upperValue localSource localSourceFirst localSourceSecond upperGradient upperHessian upperThird
      hfirst hlocalSourceFirst hlocalSourceSecond hsecond hthird hupperZero
      (fun first second hfirstTangent hsecondTangent => by
        obtain ⟨secondPartial, secondGradient, secondSource, hweak, hagree⟩ :=
          hsecondEquation second first hsecondTangent hfirstTangent
        exact ⟨secondPartial, secondGradient, secondSource, hweak, hagree⟩)
  have hupperValue : (extension 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict upper]
      oddScalar 0 (extendL2 houterUpperMeasurable (graph 0)) :=
    ae_restrict_of_ae_restrict_of_subset hupperOuter hvalue
  have hupperOriginal : oddScalar 0 (extendL2 houterUpperMeasurable (graph 0))
      =ᵐ[volume.restrict upper] (graph 0 : SpatialPoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset hupperSubset
      (oddScalar_zeroExtension_ae_on_upper houterUpperMeasurable 0 (fun _ hp => hp.2) (graph 0))
  exact ⟨upperValue, h4,
    Filter.EventuallyEq.trans h3Rep (Filter.EventuallyEq.trans hupperValue hupperOriginal)⟩

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
