module

public import JSPPenrose.BoundaryH4Assembly

/-!
The gradient produced by the second tangential weak equation agrees with
the already chosen one-sided H3 field. This identification uses uniqueness
of a first weak derivative after restricting to the open upper half-ball.
It supplies no fourth derivative as an input.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace JSPPenrose.BoundaryH4

open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

theorem derivative_class_eq_on_open_of_representations
    {outer inner : Set SpatialPoint} (houter : MeasurableSet outer) (hinner : IsOpen inner)
    (hsubset : inner ⊆ outer) (direction : SpatialIndex)
    {outerValue outerDerivative : L2D outer} {innerValue innerDerivative : L2D inner}
    (hvalue : (outerValue : SpatialPoint → ℝ) =ᵐ[volume.restrict inner] innerValue)
    (houterDerivative : HasWeakDerivOn outer direction outerValue outerDerivative)
    (hinnerDerivative : HasWeakDerivOn inner direction innerValue innerDerivative) :
    (outerDerivative : SpatialPoint → ℝ) =ᵐ[volume.restrict inner] innerDerivative := by
  let derivative := restrictL2 (Ω := inner) (extendL2 houter outerDerivative)
  have hderivative : (derivative : SpatialPoint → ℝ)
      =ᵐ[volume.restrict inner] outerDerivative :=
    coeFn_restrictL2_extendL2_of_subset houter hinner.measurableSet hsubset outerDerivative
  have hweak : HasWeakDerivOn inner direction innerValue derivative := by
    apply BoundaryH3.weakDerivOn_of_hasWeakDerivAlong (Subset.rfl : inner ⊆ inner) direction
      Filter.EventuallyEq.rfl hderivative
    exact weakDerivativeOn_restrict_of_ae_eq hsubset direction hvalue houterDerivative
  have hequal : derivative = innerDerivative :=
    NormalFourthDerivative.weakDerivOn_unique_of_isOpen hinner direction hweak hinnerDerivative
  rw [hequal] at hderivative
  exact hderivative.symm

theorem second_tangential_gradient_agrees_with_upper_H3
    (normal : SpatialIndex) (base : SpatialPoint) (radius outerRadius : ℝ)
    (hradii : radius < outerRadius) (firstDirection secondDirection : SpatialIndex)
    (outerHessian firstHessian : SpatialIndex → SpatialIndex → L2D (ball base outerRadius))
    (upperHessian : SpatialIndex → SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (upperThird : SpatialIndex → SpatialIndex → SpatialIndex →
      L2D (openUpperHalfBall normal base radius))
    (hhessian : ∀ row column,
      (outerHessian row column : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] upperHessian row column)
    (hfirstHessian : ∀ direction row, HasWeakDerivOn (ball base outerRadius) direction
      (outerHessian row firstDirection) (firstHessian direction row))
    (hupperThird : ∀ direction row column,
      HasWeakDerivOn (openUpperHalfBall normal base radius) direction
        (upperHessian row column) (upperThird direction row column)) :
    ∀ direction, (firstHessian direction secondDirection : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        upperThird direction secondDirection firstDirection := by
  intro direction
  exact derivative_class_eq_on_open_of_representations isOpen_ball.measurableSet
    (isOpen_openUpperHalfBall normal base radius)
    ((inter_subset_left : openUpperHalfBall normal base radius ⊆ ball base radius).trans
      (ball_subset_ball hradii.le)) direction (hhessian secondDirection firstDirection)
    (hfirstHessian direction secondDirection) (hupperThird direction secondDirection firstDirection)

end JSPPenrose.BoundaryH4
