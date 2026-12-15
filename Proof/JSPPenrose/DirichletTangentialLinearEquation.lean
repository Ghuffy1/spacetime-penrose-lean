module

public import JSPPenrose.DirichletFluxDerivativeDecomposition

/-! The differentiated reflected equation retains its principal and upper forcing. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection JSPPenrose.NonlinearEvans

theorem dirichlet_tangential_linear_equation
    (normal direction : SpatialIndex) (hdirection : direction ≠ normal)
    (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (upperFlux upperDerivative : SpatialIndex → L2D (ball base radius ∩ upperHalfSpace normal))
    (hupperDerivative : ∀ row, HasWeakDerivOn (ball base radius ∩ upperHalfSpace normal)
      direction (upperFlux row) (upperDerivative row))
    (flux : SpatialIndex → L2D (ball base radius)) (forcing : L2D (ball base radius))
    (upperForcing : SpatialPoint → ℝ)
    (hflux : ∀ row, (flux row : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
      signedExtension normal (-reflectionSign normal row)
        (extendL2 (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)) (upperFlux row)))
    (hweak : ∀ test : SpatialPoint → ℝ, IsTestFn (ball base radius) test →
      (∑ row : SpatialIndex, ∫ point in ball base radius, flux row point * partialD row test point) =
        ∫ point in ball base radius, forcing point * test point)
    (hforcingUpper : (forcing : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius ∩ upperHalfSpace normal)] upperForcing)
    (hforcingOdd : (forcing : SpatialPoint → ℝ) ∘ reflection normal
      =ᵐ[volume.restrict (ball base radius)] fun point => -forcing point)
    (principal : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (hessian spatial : SpatialPoint → SpatialPoint)
    (hupper : ∀ᵐ point ∂volume.restrict (ball base radius ∩ upperHalfSpace normal),
      vectorOfClasses upperDerivative point = principal point (hessian point) + spatial point)
    (hhessianParity : ∀ᵐ point ∂volume.restrict (ball base radius),
      hessian point = -reflection normal (hessian (reflection normal point))) :
    ∀ test : SpatialPoint → ℝ, IsTestFn (ball base radius) test →
      (∫ point in ball base radius, inner ℝ
        ((if 0 ≤ point normal then principal point (hessian point) else
          -reflection normal (principal (reflection normal point) (-reflection normal (hessian point)))) +
          CompactFlatHessian.dirichletReflectedVector normal
            (fun other => spatial other + upperForcing other • spatialDirection direction) point)
        (gradient test point)) = 0 := by
  obtain ⟨derivative, hderivative, hequation⟩ := reflected_tangential_flux_equation
    normal direction hdirection base hbase radius upperFlux upperDerivative hupperDerivative
    flux forcing hflux hweak
  have hupperPointwise : ∀ᵐ point ∂volume.restrict (ball base radius ∩ upperHalfSpace normal),
      WithLp.toLp 2 (fun row => upperDerivative row point) =
        principal point (hessian point) + spatial point := by
    filter_upwards [hupper, vectorOfClasses_ae upperDerivative] with point hpoint hvector
    rw [← hvector]
    exact hpoint
  have hdecomposition := signed_flux_derivative_decomposition normal base hbase radius
    upperDerivative derivative hderivative principal hessian hessian spatial hupperPointwise
    (Eventually.of_forall (fun _ => rfl)) hhessianParity
  have hforcing := odd_forcing_direction_reflection normal direction hdirection base hbase radius
    forcing upperForcing hforcingUpper hforcingOdd
  intro test htest
  calc
    _ = ∫ point in ball base radius, inner ℝ
        (vectorOfClasses derivative point + forcing point • spatialDirection direction)
        (gradient test point) := by
      apply integral_congr_ae
      filter_upwards [hdecomposition, hforcing] with point hderivativePoint hforcingPoint
      rw [hderivativePoint, hforcingPoint, dirichletReflectedVector_add]
      simp only [add_assoc]
    _ = 0 := hequation test htest

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
