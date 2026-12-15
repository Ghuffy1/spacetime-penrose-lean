module

public import JSPPenrose.H1SemilinearBoundaryH3
public import JSPPenrose.HalfBallWeakH3C1

/-!
A genuine reflected H1 solution of the shifted semilinear equation has a
C1 representative up to the flat boundary. The upper H3 derivatives are
derived from the weak equation before invoking the one-sided embedding.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.WeakRegularizedSource

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open BoundaryH3 NeumannReflection

theorem exists_boundary_C1_representative_of_regularized_H1_solution
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (base : SpatialPoint) (hbase : base 0 = 0)
    {radius h3Radius middleRadius sourceRadius h2Radius outerRadius : ℝ}
    (hradius : 0 < radius) (hfirst : radius < h3Radius) (hinner : h3Radius < middleRadius)
    (hmiddle : middleRadius < sourceRadius) (hsourceRadius : sourceRadius < h2Radius)
    (houter : h2Radius < outerRadius)
    (coefficients : BoundaryThirdDerivativeCoefficients operator base h3Radius middleRadius)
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
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 representative (closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)) ∧
      representative =ᵐ[volume.restrict (openUpperHalfBall 0 base radius)] function ∧
      (∀ index, withinPartial 0 index representative
        =ᵐ[volume.restrict (openUpperHalfBall 0 base radius)] gradient index) ∧
      ∀ point ∈ ball base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
        ContDiffWithinAt ℝ 1 representative (closedUpperHalfSpace (0 : SpatialIndex)) point := by
  obtain ⟨hessian, third, hhessian, hthird⟩ :=
    exists_upper_third_derivatives_of_regularized_H1_solution operator hoperator htransport hzeroth
      base hbase (hradius.trans hfirst) hinner hmiddle hsourceRadius houter coefficients
      coefficient weight regularizer forcing shift hcoefficient hweight hregularizer hforcing hshift
      hsymmetric hpositive hregularizerNonzero function source gradient hgradient hsource hsolution
  have hsubset : openUpperHalfBall 0 base h3Radius ⊆ ball base outerRadius :=
    inter_subset_left.trans
      (ball_subset_ball ((hinner.trans hmiddle).trans (hsourceRadius.trans houter)).le)
  have hweak : HasWeakGradOn (openUpperHalfBall 0 base h3Radius) function (fun index => gradient index) := by
    have hfull : HasWeakGradOn (ball base outerRadius) function (fun index => gradient index) := by
      intro test htest hsupport htarget index
      exact hgradient index test htest hsupport htarget
    exact hfull.mono hsubset
  exact exists_C1_representative_of_halfBall_weakH3 0 base hbase hradius hfirst function
    (fun index => (gradient index : SpatialPoint → ℝ))
    (fun index direction => (hessian direction index : SpatialPoint → ℝ))
    (fun index direction last => (third direction index last : SpatialPoint → ℝ))
    hweak hhessian (fun index direction => hthird direction index)
    ((Lp.memLp function).mono_measure (Measure.restrict_mono hsubset le_rfl))
    (fun index => (Lp.memLp (gradient index)).mono_measure (Measure.restrict_mono hsubset le_rfl))
    (fun _ _ => Lp.memLp _) (fun _ _ _ => Lp.memLp _)

end JSPPenrose.WeakRegularizedSource
