module

public import JSPPenrose.ShearedScalarSourceL2
public import JSPPenrose.ShiftedScalarSourceH1

/-!
The intrinsic lifted source agrees with the shifted coordinate source
on the strict upper part of the sheared chart. The fixed forcing
coefficient includes the Laplacian of the Neumann lift.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryPoint

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem liftedShearedSource_eq_shiftedWeightedCoordinateSourceWithin
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (coefficient : SpatialPoint → SpatialPoint) (hnormal : ∀ point, coefficient point 0 = 0)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0 coefficient)
    (hforward : ContDiffOn ℝ ∞ change change.source) (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    {domain : Set SpatialPoint} {point : SpatialPoint}
    (hdomain : domain ∈ 𝓝 point) (hpoint : point ∈ change.source) (hpositive : 0 < point 0)
    (hcoefficient : DifferentiableAt ℝ coefficient point)
    (htarget : change point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (function drift regularizer forcing lift : M → ℝ) (scale : ℝ)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (shearParametrization center coefficient point))
    (hlift : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) lift (shearParametrization center coefficient point)) :
    let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
    let parametrization := shearParametrization center coefficient
    liftedShearedSource center data coefficient function drift regularizer forcing lift scale point =
      RegularizedNorm.shiftedWeightedCoordinateSourceWithin domain (fun other => (metric other)⁻¹)
        (fun other => Real.sqrt (metric other).det * drift (parametrization other))
        (regularizer ∘ parametrization)
        (fun other => Real.sqrt (metric other).det *
          (forcing (parametrization other) + data.laplacian lift (parametrization other)))
        (lift ∘ parametrization) (function ∘ parametrization) scale point := by
  let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
  let parametrization := shearParametrization center coefficient
  let coordinateChart := (interiorSmoothCoordinateChart center.val).changeCoordinates change hforward hinverse
  have hpointInterior : point ∈ coordinateChart.chart.target := by
    refine ⟨hpoint, ?_⟩
    apply mem_interior_target center
    · exact htarget
    · rw [interior_range_modelWithCornersEuclideanHalfSpace]
      change 0 < change point 0
      rw [hformula, BoundaryShear.shearMap_normal 0 coefficient hnormal]
      exact hpositive
  have hinverseFormula : (coordinateChart.chart.symm : SpatialPoint → M) = parametrization := by
    rw [SmoothCoordinateChart.changeCoordinates_inverse, hformula]
    rfl
  have hmetricFormula : coordinateChart.metricInCoordinates data point = metric point :=
    shearedInterior_metric center data coefficient change hformula hforward hinverse hpointInterior hcoefficient
  have hshifted : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun other => function other + scale * lift other) (parametrization point) :=
    hfunction.add (mdifferentiableAt_const.mul hlift)
  have hnorm := coordinateChart.gradientNorm_sq_eq_coordinate_inner_at data
    (fun other => function other + scale * lift other) hpointInterior
    (by simpa only [hinverseFormula] using hshifted)
  rw [hinverseFormula] at hnorm
  unfold coordinatePrincipal at hnorm
  rw [hmetricFormula] at hnorm
  have hcoordinateFunction : ((fun other => function other + scale * lift other) ∘ parametrization) =
      (fun other => function (parametrization other) + scale * lift (parametrization other)) := rfl
  rw [hcoordinateFunction] at hnorm
  have hgradientWithin : gradientWithin
      (fun other => function (parametrization other) + scale * lift (parametrization other)) domain point =
      gradient (fun other => function (parametrization other) + scale * lift (parametrization other)) point := by
    unfold gradientWithin gradient
    rw [fderivWithin_of_mem_nhds hdomain]
  dsimp only [metric, parametrization] at hgradientWithin hnorm
  simp only [liftedShearedSource, RegularizedNorm.shiftedWeightedCoordinateSourceWithin,
    RegularizedNorm.weightedCoordinateSourceWithin, SmoothInitialData.regularizedLaplacianSource,
    SmoothInitialData.regularizedGradientNorm, RegularizedNorm.metricValue, Function.comp_apply,
    hgradientWithin]
  rw [hnorm]
  ring

end

end JSPPenrose.BoundaryPoint
