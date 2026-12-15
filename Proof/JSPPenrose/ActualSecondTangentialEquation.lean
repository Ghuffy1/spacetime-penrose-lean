module

public import JSPPenrose.ReflectedTangentialC3Data
public import JSPPenrose.SecondTangentialWeakEquation

/-!
The twice-tangential coefficient bundle supplies the actual first and
second differentiated weak equations. The first equation uses the
global weak derivative of the Lipschitz first coefficient. Its source
is then identified with the local C3 second jet before the second
differentiation.

The third-derivative fields in the final theorem are H3 input. Every
derivative conclusion belongs to the second tangential equation. No
fourth-derivative hypothesis enters these results.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal

namespace JSPPenrose.BoundaryH4

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

theorem exists_first_equation_of_twiceTangentialData
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (normal tangent : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (coefficients : TwiceTangentialCoefficientData operator.toEllipticCoeff normal tangent base radius)
    (function source sourceDerivative : L2D (ball base radius))
    (gradient : SpatialIndex → L2D (ball base radius))
    (hessian : SpatialIndex → SpatialIndex → L2D (ball base radius))
    (hgradient : ∀ index, HasWeakDerivOn (ball base radius) index function (gradient index))
    (hhessian : ∀ first second, HasWeakDerivOn (ball base radius) first
      (gradient second) (hessian first second))
    (hsource : HasWeakDerivOn (ball base radius) tangent source sourceDerivative)
    (hsolution : LocalWeakSol (ball base radius) operator.a operator.b operator.c
      source function (fun index => gradient index)) :
    ∃ firstSource : L2D (ball base radius),
      firstSource =ᵐ[volume.restrict (ball base radius)] (fun point => sourceDerivative point +
        ∑ row, ∑ column,
          (coefficients.second row column point * gradient row point +
            coefficients.first row column point * hessian column row point)) ∧
      IsLocalWeakSolution operator (ball base radius)
        (WithLp.toLp 2 (Fin.cons (gradient tangent) (fun index => hessian index tangent)) :
          H1amb (ball base radius)) firstSource := by
  obtain ⟨firstSource, hrepresentation, _hbound, hfirstSolution⟩ :=
    BoundaryH3.exists_differentiated_isLocalWeakSolution isOpen_ball operator hoperator
      htransport hzeroth tangent coefficients.first
      (fun row column => partialD column (coefficients.first row column))
      coefficients.first_eq (fun row column => coefficients.firstPair column row column)
      coefficients.firstBound coefficients.firstDerivativeBound coefficients.first_bound
      (fun row column => coefficients.firstDerivative_bound column row column)
      function gradient hessian source sourceDerivative hgradient hhessian hsource hsolution
  refine ⟨firstSource, ?_, hfirstSolution⟩
  filter_upwards [hrepresentation, Filter.eventually_all.mpr (fun row =>
    Filter.eventually_all.mpr (coefficients.second_eq row))] with point hrepresentation hsecond
  simpa only [hsecond] using hrepresentation

/-- The coefficient constructor closes every multiplier premise in the
second tangential equation. The supplied weak derivatives have order at
most three in the solution and order at most two in its scalar source. -/
theorem exists_second_equation_of_twiceTangentialData
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (normal firstDirection secondDirection : SpatialIndex)
    (hsecondDirection : secondDirection ≠ normal)
    (base : SpatialPoint) (radius : ℝ)
    (firstCoefficients : TwiceTangentialCoefficientData operator.toEllipticCoeff
      normal firstDirection base radius)
    (nextCoefficients : TwiceTangentialCoefficientData operator.toEllipticCoeff
      normal secondDirection base radius)
    (function source sourceDerivative sourceSecond : L2D (ball base radius))
    (gradient : SpatialIndex → L2D (ball base radius))
    (hessian directionalThird firstHessian : SpatialIndex → SpatialIndex → L2D (ball base radius))
    (hgradient : ∀ index, HasWeakDerivOn (ball base radius) index function (gradient index))
    (hhessian : ∀ first second, HasWeakDerivOn (ball base radius) first
      (gradient second) (hessian first second))
    (hdirectionalThird : ∀ row column, HasWeakDerivOn (ball base radius) secondDirection
      (hessian column row) (directionalThird column row))
    (hfirstHessian : ∀ row column, HasWeakDerivOn (ball base radius) row
      (hessian column firstDirection) (firstHessian row column))
    (hsource : HasWeakDerivOn (ball base radius) firstDirection source sourceDerivative)
    (hsourceSecond : HasWeakDerivOn (ball base radius) secondDirection sourceDerivative sourceSecond)
    (hsolution : LocalWeakSol (ball base radius) operator.a operator.b operator.c
      source function (fun index => gradient index)) :
    ∃ secondSource : L2D (ball base radius),
      IsLocalWeakSolution operator (ball base radius)
        (WithLp.toLp 2 (Fin.cons (hessian secondDirection firstDirection)
          (fun index => firstHessian index secondDirection)) : H1amb (ball base radius))
        secondSource := by
  obtain ⟨firstSource, hfirstRepresentation, hfirstSolution⟩ :=
    exists_first_equation_of_twiceTangentialData operator hoperator htransport hzeroth
      normal firstDirection base radius firstCoefficients
      function source sourceDerivative gradient hessian hgradient hhessian hsource hsolution
  have hfirstLocal : LocalWeakSol (ball base radius) operator.a operator.b operator.c
      firstSource (gradient firstDirection) (fun index => hessian index firstDirection) := by
    apply (isLocalWeakSolution_iff_localWeakSol operator hfirstSolution.1
      (u := (gradient firstDirection : SpatialPoint → ℝ))
      (f := (firstSource : SpatialPoint → ℝ))
      (G := fun index => (hessian index firstDirection : SpatialPoint → ℝ))
      ?_ (fun index => ?_) Filter.EventuallyEq.rfl).mp hfirstSolution
    · exact Filter.EventuallyEq.rfl
    · exact Filter.EventuallyEq.rfl
  obtain ⟨_firstSourceDerivative, secondSource, _hderivative, _hbound,
      _hrepresentation, _hsecondBound, hsecondSolution⟩ :=
    BoundaryH3.exists_second_differentiated_isLocalWeakSolution isOpen_ball operator hoperator
      htransport hzeroth firstDirection secondDirection
      firstCoefficients.first firstCoefficients.second
      (fun row column => partialD secondDirection (firstCoefficients.first row column))
      (firstCoefficients.third secondDirection)
      (fun row column => firstCoefficients.firstPair secondDirection row column)
      (fun row column => firstCoefficients.secondPair secondDirection row column hsecondDirection)
      firstCoefficients.firstBound firstCoefficients.secondBound
      firstCoefficients.firstDerivativeBound firstCoefficients.thirdBound
      firstCoefficients.first_bound firstCoefficients.second_bound
      (fun row column => firstCoefficients.firstDerivative_bound secondDirection row column)
      (firstCoefficients.third_bound secondDirection)
      nextCoefficients.first (fun row column => partialD column (nextCoefficients.first row column))
      nextCoefficients.first_eq (fun row column => nextCoefficients.firstPair column row column)
      nextCoefficients.firstBound nextCoefficients.firstDerivativeBound
      nextCoefficients.first_bound (fun row column => nextCoefficients.firstDerivative_bound column row column)
      gradient hessian directionalThird firstHessian sourceDerivative sourceSecond firstSource
      hhessian hdirectionalThird hfirstHessian hsourceSecond hfirstRepresentation hfirstLocal
  exact ⟨secondSource, hsecondSolution⟩

/-- Actual one-sided C3 coefficient geometry yields the differentiated
equation once the preceding H3 step has supplied its third fields. -/
theorem exists_second_tangential_equation_of_oneSided_C3
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (normal firstDirection secondDirection : SpatialIndex)
    (hfirstDirection : firstDirection ≠ normal) (hsecondDirection : secondDirection ≠ normal)
    (base : SpatialPoint) (hbase : base normal = 0)
    (radius outerRadius : ℝ) (hradius : 0 ≤ radius) (houter : radius < outerRadius)
    (matrix : TensorField)
    (hregular : ∀ row column, ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 3 (fun other => matrix other row column)
        (closedUpperHalfSpace normal) point)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point ∈ ball base outerRadius, point normal = 0 → matrix point row column = 0)
    (hop : ∀ point ∈ ball base radius, operator.a point = reflectedMatrix normal matrix point)
    (function source sourceDerivative sourceSecond : L2D (ball base radius))
    (gradient : SpatialIndex → L2D (ball base radius))
    (hessian directionalThird firstHessian : SpatialIndex → SpatialIndex → L2D (ball base radius))
    (hgradient : ∀ index, HasWeakDerivOn (ball base radius) index function (gradient index))
    (hhessian : ∀ first second, HasWeakDerivOn (ball base radius) first
      (gradient second) (hessian first second))
    (hdirectionalThird : ∀ row column, HasWeakDerivOn (ball base radius) secondDirection
      (hessian column row) (directionalThird column row))
    (hfirstHessian : ∀ row column, HasWeakDerivOn (ball base radius) row
      (hessian column firstDirection) (firstHessian row column))
    (hsource : HasWeakDerivOn (ball base radius) firstDirection source sourceDerivative)
    (hsourceSecond : HasWeakDerivOn (ball base radius) secondDirection sourceDerivative sourceSecond)
    (hsolution : LocalWeakSol (ball base radius) operator.a operator.b operator.c
      source function (fun index => gradient index)) :
    ∃ secondSource : L2D (ball base radius),
      IsLocalWeakSolution operator (ball base radius)
        (WithLp.toLp 2 (Fin.cons (hessian secondDirection firstDirection)
          (fun index => firstHessian index secondDirection)) : H1amb (ball base radius))
        secondSource := by
  obtain ⟨firstCoefficients⟩ := exists_twiceTangentialCoefficientData operator.toEllipticCoeff
    normal firstDirection hfirstDirection base hbase radius outerRadius hradius houter matrix
    hregular hmixed hop
  obtain ⟨nextCoefficients⟩ := exists_twiceTangentialCoefficientData operator.toEllipticCoeff
    normal secondDirection hsecondDirection base hbase radius outerRadius hradius houter matrix
    hregular hmixed hop
  exact exists_second_equation_of_twiceTangentialData operator hoperator htransport hzeroth
    normal firstDirection secondDirection hsecondDirection base radius firstCoefficients nextCoefficients
    function source sourceDerivative sourceSecond gradient hessian directionalThird firstHessian
    hgradient hhessian hdirectionalThird hfirstHessian hsource hsourceSecond hsolution

/-- Only two tangential derivatives of the reflected source are used.
They follow from one-sided H2 source data on a larger upper half-ball,
even if the reflected source has a normal derivative jump. -/
theorem exists_second_tangential_equation_of_upper_source_H2
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (normal firstDirection secondDirection : SpatialIndex)
    (hfirstDirection : firstDirection ≠ normal) (hsecondDirection : secondDirection ≠ normal)
    (base : SpatialPoint) (hbase : base normal = 0)
    (radius outerRadius : ℝ) (hradius : 0 < radius) (houter : radius < outerRadius)
    (matrix : TensorField)
    (hregular : ∀ row column, ∀ point ∈ closedBall base radius ∩
        NeumannReflection.closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 3 (fun other => matrix other row column)
        (NeumannReflection.closedUpperHalfSpace normal) point)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point ∈ ball base outerRadius, point normal = 0 → matrix point row column = 0)
    (hop : ∀ point ∈ ball base radius,
      operator.a point = NeumannReflection.reflectedMatrix normal matrix point)
    (sourceFunction : SpatialPoint → ℝ)
    (sourceFirst sourceSecond : SpatialIndex → SpatialPoint → ℝ)
    (hsourceMem : MemLp sourceFunction 2
      (volume.restrict (ball base outerRadius ∩ NeumannReflection.upperHalfSpace normal)))
    (hfirstMem : ∀ index, MemLp (sourceFirst index) 2
      (volume.restrict (ball base outerRadius ∩ NeumannReflection.upperHalfSpace normal)))
    (hsecondMem : ∀ index, MemLp (sourceSecond index) 2
      (volume.restrict (ball base outerRadius ∩ NeumannReflection.upperHalfSpace normal)))
    (hsourceWeak : HasWeakGradOn (ball base outerRadius ∩ NeumannReflection.upperHalfSpace normal)
      sourceFunction sourceFirst)
    (hfirstWeak : HasWeakGradOn (ball base outerRadius ∩ NeumannReflection.upperHalfSpace normal)
      (sourceFirst firstDirection) sourceSecond)
    (function source : L2D (ball base radius))
    (hsourceRep : source =ᵐ[volume.restrict (ball base radius)]
      NeumannReflection.evenExtension normal sourceFunction)
    (gradient : SpatialIndex → L2D (ball base radius))
    (hessian directionalThird firstHessian : SpatialIndex → SpatialIndex → L2D (ball base radius))
    (hgradient : ∀ index, HasWeakDerivOn (ball base radius) index function (gradient index))
    (hhessian : ∀ first second, HasWeakDerivOn (ball base radius) first
      (gradient second) (hessian first second))
    (hdirectionalThird : ∀ row column, HasWeakDerivOn (ball base radius) secondDirection
      (hessian column row) (directionalThird column row))
    (hfirstHessian : ∀ row column, HasWeakDerivOn (ball base radius) row
      (hessian column firstDirection) (firstHessian row column))
    (hsolution : LocalWeakSol (ball base radius) operator.a operator.b operator.c
      source function (fun index => gradient index)) :
    ∃ secondDatum : L2D (ball base radius),
      IsLocalWeakSolution operator (ball base radius)
        (WithLp.toLp 2 (Fin.cons (hessian secondDirection firstDirection)
          (fun index => firstHessian index secondDirection)) : H1amb (ball base radius))
        secondDatum := by
  obtain ⟨sourceValue, sourceDerivative, sourceSecondDerivative,
      hvalue, _hfirstValue, _hsecondValue, hfirstDerivative, hsecondDerivative⟩ :=
    BoundaryH3.exists_tangential_second_derivative_of_evenExtension normal firstDirection secondDirection
      hfirstDirection hsecondDirection base hbase outerRadius radius hradius houter
      sourceFunction sourceFirst sourceSecond hsourceMem hfirstMem hsecondMem hsourceWeak hfirstWeak
  have hsourceClass : sourceValue = source := Lp.ext (hvalue.trans hsourceRep.symm)
  rw [hsourceClass] at hfirstDerivative
  exact exists_second_tangential_equation_of_oneSided_C3 operator hoperator htransport hzeroth
    normal firstDirection secondDirection hfirstDirection hsecondDirection base hbase
    radius outerRadius hradius.le houter matrix hregular hmixed hop
    function source sourceDerivative sourceSecondDerivative gradient hessian directionalThird firstHessian
    hgradient hhessian hdirectionalThird hfirstHessian hfirstDerivative hsecondDerivative hsolution

end JSPPenrose.BoundaryH4
