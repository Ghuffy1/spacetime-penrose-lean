module

public import JSPPenrose.TangentialL2FluxEquation

/-! The actual tangential flux derivative yields its reflected weak equation. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection JSPPenrose.NonlinearEvans

theorem reflected_tangential_flux_equation
    (normal direction : SpatialIndex) (hdirection : direction ≠ normal)
    (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (upperFlux upperDerivative : SpatialIndex → L2D (ball base radius ∩ upperHalfSpace normal))
    (hupperDerivative : ∀ row, HasWeakDerivOn (ball base radius ∩ upperHalfSpace normal)
      direction (upperFlux row) (upperDerivative row))
    (flux : SpatialIndex → L2D (ball base radius)) (forcing : L2D (ball base radius))
    (hflux : ∀ row, (flux row : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
      signedExtension normal (-reflectionSign normal row)
        (extendL2 (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)) (upperFlux row)))
    (hweak : ∀ test : SpatialPoint → ℝ, IsTestFn (ball base radius) test →
      (∑ row : SpatialIndex, ∫ point in ball base radius, flux row point * partialD row test point) =
        ∫ point in ball base radius, forcing point * test point) :
    ∃ derivative : SpatialIndex → L2D (ball base radius),
      (∀ row, (derivative row : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
        signedExtension normal (-reflectionSign normal row)
          (extendL2 (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal))
            (upperDerivative row))) ∧
      ∀ test : SpatialPoint → ℝ, IsTestFn (ball base radius) test →
        (∫ point in ball base radius, inner ℝ
          (vectorOfClasses derivative point + forcing point • spatialDirection direction)
          (gradient test point)) = 0 := by
  have hexists (row : SpatialIndex) : ∃ derivative : L2D (ball base radius),
      HasWeakDerivOn (ball base radius) direction (flux row) derivative ∧
      ((derivative : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
        signedExtension normal (-reflectionSign normal row)
          (extendL2 (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal))
            (upperDerivative row))) :=
    exists_tangential_weakDerivative_of_signed_L2_at_face_center normal direction hdirection base hbase radius
      (-reflectionSign normal row) (upperFlux row) (upperDerivative row) (hupperDerivative row)
      (flux row) (hflux row)
  choose derivative hderivative hformula using hexists
  exact ⟨derivative, hformula,
    differentiated_flux_equation_of_L2_tangential_derivatives (ball base radius) direction
      flux derivative forcing hderivative hweak⟩

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
