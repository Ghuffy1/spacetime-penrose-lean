module

public import JSPPenrose.BoundaryLinearH2Base
public import JSPPenrose.HigherBoundaryDerivativeAssembly
public import JSPPenrose.WeakEquationExpansion

/-!
The expanded weak equation on the open upper half-ball uses the actual
one-sided coefficient derivatives. This transfers the full-ball H2
fields to the precise normal-recovery identity used in the higher-order
boundary induction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise

namespace JSPPenrose.BoundaryHigherRegularity

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

/-- On the strict upper half-ball the reflected coefficient and its weak
first derivative are the original upper-side coefficient and derivative. -/
theorem coefficient_derivative_eq_on_upper
    (normal direction : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (matrix : TensorField) (operator : FullEllipticOp 3)
    (hprincipal : ∀ point ∈ ball base radius,
      operator.a point = reflectedMatrix normal matrix point)
    (row column : SpatialIndex) :
    coeffDa operator.toEllipticCoeff direction row column
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        withinPartial normal direction (fun other => matrix other row column) := by
  filter_upwards [ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
    with point hpoint
  have hequal : (fun other => operator.a other row column) =ᶠ[𝓝 point]
      (fun other => matrix other row column) := by
    filter_upwards [(isOpen_openUpperHalfBall normal base radius).mem_nhds hpoint]
      with other hother
    rw [hprincipal other hother.1]
    exact signedExtension_of_nonneg normal _ _ (show 0 < other normal from hother.2).le
  have hderivative := congrArg (fun value : SpatialPoint →L[ℝ] ℝ =>
    value (EuclideanSpace.single direction 1)) hequal.fderiv_eq
  change partialD direction (fun other => operator.a other row column) point = _
  rw [show partialD direction (fun other => operator.a other row column) point =
    partialD direction (fun other => matrix other row column) point from hderivative]
  exact (withinPartial_eq_partialDerivative normal direction
    (fun other => matrix other row column) (show 0 < point normal from hpoint.2)).symm

/-- The normal-recovery equation is derived from the genuine weak solution
and genuine weak Hessian, with all fields restricted to the upper half-ball. -/
theorem expanded_upper_equation_of_full_weak_solution
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (matrix : TensorField)
    (hprincipal : ∀ point ∈ ball base radius,
      operator.a point = reflectedMatrix normal matrix point)
    (solution : H1amb (ball base radius)) (source : L2D (ball base radius))
    (hessian : SpatialIndex → SpatialIndex → L2D (ball base radius))
    (hsolution : IsLocalWeakSolution operator (ball base radius) solution source)
    (hhessian : ∀ first second, HasWeakDerivOn (ball base radius) first
      (solution second.succ) (hessian first second)) :
    ∀ᵐ point ∂(volume.restrict (openUpperHalfBall normal base radius)),
      restrictUpper normal base radius source point + ∑ row, ∑ column,
        (withinPartial normal column (fun other => matrix other row column) point *
          restrictUpper normal base radius (solution row.succ) point +
          matrix point row column * restrictUpper normal base radius (hessian column row) point) = 0 := by
  let upper := openUpperHalfBall normal base radius
  let restrict := restrictUpper normal base radius
  have hopen : IsOpen upper := isOpen_openUpperHalfBall normal base radius
  have hlocal : LocalWeakSol (ball base radius) operator.a operator.b operator.c source
      (solution 0) (fun index => solution index.succ) :=
    (isLocalWeakSolution_iff_localWeakSol operator hsolution.1
      (u := (solution 0 : SpatialPoint → ℝ)) (f := (source : SpatialPoint → ℝ))
      (G := fun index => (solution index.succ : SpatialPoint → ℝ))
      EventuallyEq.rfl (fun _ => EventuallyEq.rfl) EventuallyEq.rfl).mp hsolution
  have hrestricted := localWeakSol_restrictL2 isOpen_ball.measurableSet hopen.measurableSet
    (show upper ⊆ ball base radius from inter_subset_left) operator (solution 0) source
      (fun index => solution index.succ) hlocal
  have hzero : LocalWeakSol upper operator.a (fun _ _ => 0) (fun _ => 0)
      (restrict source) (restrict (solution 0)) (fun index => restrict (solution index.succ)) := by
    simpa only [restrict, restrictUpper, htransport, hzeroth] using hrestricted
  have hhessianUpper (first second : SpatialIndex) : HasWeakDerivOn upper first
      (restrict (solution second.succ)) (restrict (hessian first second)) :=
    (hhessian first second).restrict isOpen_ball.measurableSet hopen.measurableSet inter_subset_left
  have hexpanded := BoundaryH3.weak_equation_expanded_ae hopen operator hoperator
    (restrict (solution 0)) (restrict source) (fun index => restrict (solution index.succ))
    (fun first second => restrict (hessian first second)) hhessianUpper hzero
  have hderivative (row column : SpatialIndex) := coefficient_derivative_eq_on_upper
    normal column base radius matrix operator hprincipal row column
  filter_upwards [hexpanded, ae_restrict_mem hopen.measurableSet,
    Filter.eventually_all.mpr (fun row => Filter.eventually_all.mpr (hderivative row))]
    with point hequation hpoint hderivativePoint
  have hmatrix (row column : SpatialIndex) : operator.a point row column = matrix point row column := by
    rw [hprincipal point hpoint.1]
    exact signedExtension_of_nonneg normal _ _ (show 0 < point normal from hpoint.2).le
  simpa only [hderivativePoint, hmatrix] using hequation

/-- Once tangential gradients have the preceding higher order, the actual
weak PDE recovers every remaining derivative, including the pure normal one. -/
theorem upper_gain_from_tangential_gain
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius) (order : ℕ)
    (matrix : TensorField)
    (hmatrix : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ matrix (closedUpperHalfSpace normal) point)
    (hpositive : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      0 < matrix point normal normal)
    (hprincipal : ∀ point ∈ ball base radius,
      operator.a point = reflectedMatrix normal matrix point)
    (solution : H1amb (ball base radius)) (source : L2D (ball base radius))
    (hessian : SpatialIndex → SpatialIndex → L2D (ball base radius))
    (hsolution : IsLocalWeakSolution operator (ball base radius) solution source)
    (hhessian : ∀ first second, HasWeakDerivOn (ball base radius) first
      (solution second.succ) (hessian first second))
    (hsource : HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) order
      (restrictUpper normal base radius source))
    (hprevious : HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) (order + 1)
      (restrictUpper normal base radius (solution 0)))
    (htangential : ∀ direction, direction ≠ normal →
      HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) (order + 1)
        (restrictUpper normal base radius (solution direction.succ))) :
    Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) (order + 2)
      (restrictUpper normal base radius (solution 0))) := by
  let upper := openUpperHalfBall normal base radius
  let restrict := restrictUpper normal base radius
  have hopen : IsOpen upper := isOpen_openUpperHalfBall normal base radius
  have hgradient (index : SpatialIndex) : HasWeakDerivOn upper index
      (restrict (solution 0)) (restrict (solution index.succ)) :=
    (hasWeakDerivOn_of_mem_W12 hsolution.1 index).restrict
      isOpen_ball.measurableSet hopen.measurableSet inter_subset_left
  have hhessianUpper (first second : SpatialIndex) : HasWeakDerivOn upper first
      (restrict (solution second.succ)) (restrict (hessian first second)) :=
    (hhessian first second).restrict isOpen_ball.measurableSet hopen.measurableSet inter_subset_left
  have hfirst (index : SpatialIndex) : hprevious.D [index] = restrict (solution index.succ) :=
    NormalFourthDerivative.weakDerivOn_unique_of_isOpen hopen index
      (hprevious.hasWeakDerivOn_D_singleton index) (hgradient index)
  have hlower (index : SpatialIndex) : HasIteratedWeakDerivOn upper order
      (restrict (solution index.succ)) := (hprevious.deriv index).congr (hfirst index)
  exact HigherNormalRecovery.full_regular_of_tangential_regular_and_equation normal base hbase
    radius hradius order matrix hmatrix hpositive (restrict (solution 0)) (restrict source)
    (fun index => restrict (solution index.succ)) (fun first second => restrict (hessian first second))
    hgradient hhessianUpper hsource hlower htangential
    (expanded_upper_equation_of_full_weak_solution operator hoperator htransport hzeroth
      normal base radius matrix hprincipal solution source hessian hsolution hhessian)

end JSPPenrose.BoundaryHigherRegularity
