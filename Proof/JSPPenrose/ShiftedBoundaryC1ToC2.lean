module

public import JSPPenrose.ShiftedBoundaryH4
public import JSPPenrose.ScalarHalfBallH4C2

/-!
One-sided C2 regularity of the actual homogeneous-Neumann unknown follows
from its H3 derivatives and its shifted semilinear equation. The source is
evaluated at function + scale * lift, with the fixed lift correction in the
forcing. Second tangential weak equations remain explicit hypotheses.
The boundary assembly constructs the H4 family used by the embedding.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.BoundaryH4

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

theorem contDiffWithinAt_two_of_C1_shifted_semilinear_and_second_equations
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {innerRadius radius middleRadius outerRadius : ℝ}
    (hinner : 0 < innerRadius) (hinnerRadius : innerRadius < radius)
    (hmiddle : radius < middleRadius) (houter : middleRadius < outerRadius)
    (principal coefficient : TensorField) (weight regularizer forcing lift function : SpatialPoint → ℝ)
    (hprincipal : ∀ row column, ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 3 (fun other => principal other row column)
        (closedUpperHalfSpace normal) point)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hpositive : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ellipticity ≤ principal point normal normal)
    (hoperator_eq : ∀ point ∈ ball base middleRadius,
      operator.a point = reflectedMatrix normal principal point)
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
    (scale : ℝ) (hscale : scale ≠ 0)
    (hsolution : LocalWeakSol (openUpperHalfBall normal base middleRadius)
      operator.a operator.b operator.c
      (RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace normal)
        coefficient weight regularizer forcing lift function scale)
      function (fun index => withinPartial normal index function))
    (hsecondEquation : ∀ first second, first ≠ normal → second ≠ normal →
      ∃ secondPartial : L2D (ball base middleRadius),
        ∃ secondGradient : SpatialIndex → L2D (ball base middleRadius),
          ∃ secondSource : L2D (ball base middleRadius),
            IsLocalWeakSolution operator (ball base middleRadius)
              (WithLp.toLp 2 (Fin.cons secondPartial secondGradient) : H1amb (ball base middleRadius))
              secondSource ∧
            ∀ direction, (secondGradient direction : SpatialPoint → ℝ)
              =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] third second first direction) :
    ∀ point ∈ ball base innerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 function (closedUpperHalfSpace normal) point := by
  obtain ⟨functionClass, hfunctionClass, derivatives⟩ :=
    exists_H4_of_oneSided_C1_shifted_semilinear_and_H3 operator hoperator htransport hzeroth
      normal base hbase (hinner.trans hinnerRadius) hmiddle houter principal coefficient
      weight regularizer forcing lift function hprincipal ellipticity hellipticity hpositive hoperator_eq
      hcoefficient hweight hregularizer hforcing hlift hfunction hessian third hhessian hthird
      hhessianL2 hthirdL2 hcoercive hregularizerNonzero scale hscale hsolution hsecondEquation
  obtain ⟨derivatives⟩ := derivatives
  have hcontinuous : ContinuousOn function (closedBall base radius ∩ closedUpperHalfSpace normal) := by
    intro point hpoint
    have houterPoint : point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal :=
      ⟨closedBall_subset_closedBall (hmiddle.trans houter).le hpoint.1, hpoint.2⟩
    exact (hfunction point houterPoint).continuousWithinAt.mono inter_subset_right
  intro point hpoint
  exact contDiffWithinAt_two_of_halfBall_hasIteratedWeakDerivOn_four
    normal base hbase hinner hinnerRadius functionClass derivatives (Subset.rfl)
    function hcontinuous hfunctionClass hpoint

end JSPPenrose.BoundaryH4
