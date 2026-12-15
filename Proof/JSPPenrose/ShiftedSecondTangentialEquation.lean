module

public import JSPPenrose.SecondTangentialEquationAssembly
public import JSPPenrose.ShiftedHalfBallSourceH2

/-!
The actual shifted regularized scalar source supplies the one-sided H2
datum used by the second tangential equation. Its gradient is evaluated
at function + scale * lift. The forcing field already contains the
fixed Laplacian-of-lift correction appropriate to the equation.

Five nested radii keep the source bootstrap, full-ball H2 estimate,
first differentiated estimate, and second differentiated equation on
their respective domains.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.BoundaryH4

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection JSPPenrose.WeakRegularizedSource

theorem exists_second_equations_of_C1_shifted_semilinear_and_H3
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius middleRadius h2Radius sourceRadius outerRadius : ℝ}
    (hradius : 0 < radius) (hmiddle : radius < middleRadius)
    (hh2 : middleRadius < h2Radius) (hsource : h2Radius < sourceRadius)
    (houter : sourceRadius < outerRadius)
    (principal coefficient : TensorField) (weight regularizer forcing lift function : SpatialPoint → ℝ)
    (hprincipal : ∀ row column, ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 3 (fun other => principal other row column)
        (closedUpperHalfSpace normal) point)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point ∈ ball base sourceRadius, point normal = 0 → principal point row column = 0)
    (hoperator_eq : ∀ point ∈ ball base h2Radius,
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
    (hsolution : LocalWeakSol (ball base sourceRadius) operator.a operator.b operator.c
      (evenExtension normal
        (RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace normal)
          coefficient weight regularizer forcing lift function scale))
      (evenExtension normal function)
      (gradientExtension normal (fun index => withinPartial normal index function))) :
    ∀ first second, first ≠ normal → second ≠ normal →
      ∃ secondPartial : L2D (ball base middleRadius),
        ∃ secondGradient : SpatialIndex → L2D (ball base middleRadius),
          ∃ secondSource : L2D (ball base middleRadius),
            IsLocalWeakSolution operator (ball base middleRadius)
              (WithLp.toLp 2 (Fin.cons secondPartial secondGradient) : H1amb (ball base middleRadius))
              secondSource ∧
            ∀ direction, (secondGradient direction : SpatialPoint → ℝ)
              =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] third second first direction := by
  have hsourcePositive : 0 < sourceRadius := ((hradius.trans hmiddle).trans hh2).trans hsource
  obtain ⟨sourceData⟩ := shifted_coordinate_source_H2_of_C1Within_and_weak_H3
    normal base hbase hsourcePositive houter coefficient weight regularizer forcing lift function
    hcoefficient hweight hregularizer hforcing hlift hfunction hessian third
    hhessian hthird hhessianL2 hthirdL2 hcoercive hregularizerNonzero scale hscale
  have hsourceCompact : closedBall base sourceRadius ∩ closedUpperHalfSpace normal ⊆
      closedBall base outerRadius ∩ closedUpperHalfSpace normal :=
    inter_subset_inter_left _ (closedBall_subset_closedBall houter.le)
  have hinnerOuter : openUpperHalfBall normal base radius ⊆ openUpperHalfBall normal base outerRadius :=
    inter_subset_inter_left _ (ball_subset_ball (hmiddle.trans (hh2.trans (hsource.trans houter))).le)
  have hconstructed := exists_second_equations_of_C1Within_reflected_solution operator hoperator
    htransport hzeroth normal base hbase hradius hmiddle hh2 hsource principal hprincipal hmixed hoperator_eq
    function (RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace normal)
      coefficient weight regularizer forcing lift function scale)
    (fun point hp => hfunction point (hsourceCompact hp)) sourceData hessian third
    (fun first => (hhessian first).mono hinnerOuter)
    (fun first second => (hthird first second).mono hinnerOuter)
    (fun first second => (hhessianL2 first second).mono_measure (Measure.restrict_mono hinnerOuter le_rfl))
    (fun first second direction => (hthirdL2 first second direction).mono_measure
      (Measure.restrict_mono hinnerOuter le_rfl)) hsolution
  intro first second hfirstTangent hsecondTangent
  exact hconstructed second first hsecondTangent hfirstTangent

end JSPPenrose.BoundaryH4
