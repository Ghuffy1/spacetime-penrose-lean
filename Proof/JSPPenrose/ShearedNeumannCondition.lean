module

public import JSPPenrose.BoundaryShearCoordinates
public import JSPPenrose.BoundaryScalarFlux

/-!
The zero conormal condition becomes the ordinary normal derivative zero
after the boundary shear chosen from the inverse metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.BoundaryShear

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

variable {dimension : ℕ}

theorem orthogonalizing_direction (normal : Fin dimension) (matrix : CoordinateMatrix dimension)
    (hpositive : 0 < matrix normal normal) :
    (fun index => (EuclideanSpace.single normal (1 : ℝ) : CoordinateSpace dimension) index +
      orthogonalizingCoefficient normal matrix index) =
      fun index => (matrix normal normal)⁻¹ * matrix index normal := by
  funext index
  by_cases hindex : index = normal
  · subst index
    simp [orthogonalizingCoefficient, hpositive.ne']
  · simp only [orthogonalizingCoefficient, ite_eq_right hindex, PiLp.single_apply,
      zero_add]
    ring

theorem shearDerivative_normal_direction (normal : Fin dimension)
    (matrix : CoordinateSpace dimension → CoordinateMatrix dimension)
    {point : CoordinateSpace dimension} (hpoint : point normal = 0)
    (hpositive : 0 < matrix point normal normal) :
    shearDerivative normal (boundaryCoefficient normal matrix) point (EuclideanSpace.single normal 1) =
      WithLp.toLp 2 (fun index => (matrix point normal normal)⁻¹ * matrix point index normal) := by
  have hcoefficient : (fun index => boundaryCoefficient normal matrix point index) =
      orthogonalizingCoefficient normal (matrix point) := by
    funext index
    simp only [boundaryCoefficient, PiLp.toLp_apply, normalProjection_fix normal hpoint]
  ext index
  have h := congrFun (orthogonalizing_direction normal (matrix point) hpositive) index
  simpa [shearDerivative, hpoint, hcoefficient, PiLp.single_apply, PiLp.toLp_apply] using h

theorem scalarDerivative_shear_normal (normal : Fin dimension)
    (matrix : CoordinateSpace dimension → CoordinateMatrix dimension)
    {point : CoordinateSpace dimension} (hpoint : point normal = 0)
    (hpositive : 0 < matrix point normal normal)
    (hsymmetric : (matrix point).IsSymm)
    (differential : CoordinateSpace dimension →L[ℝ] ℝ) :
    differential (shearDerivative normal (boundaryCoefficient normal matrix) point
      (EuclideanSpace.single normal 1)) =
      (matrix point normal normal)⁻¹ *
        (∑ index, matrix point normal index * differential (EuclideanSpace.single index 1))
        := by
  rw [shearDerivative_normal_direction normal matrix hpoint hpositive]
  have hvector : (WithLp.toLp 2
      (fun index => (matrix point normal normal)⁻¹ * matrix point index normal) :
        CoordinateSpace dimension) =
      (matrix point normal normal)⁻¹ • ∑ index, matrix point index normal •
        EuclideanSpace.single index 1 := by
    ext index
    simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  rw [hvector, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro index _
  rw [hsymmetric.apply normal index]

end JSPPenrose.BoundaryShear

namespace JSPPenrose.BoundaryPoint

open Filter Manifold Matrix Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem shearedScalar_normalDerivative (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function : M → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target) (hzero : point 0 = 0)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function
      ((extChartAt (𝓡∂ 3) center.val).symm point)) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun other => (metricInBoundaryCoordinates center data other)⁻¹)
    fderivWithin ℝ (function ∘ shearParametrization center coefficient)
        (range (𝓡∂ 3)) point (spatialDirection 0) =
      ((metricInBoundaryCoordinates center data point)⁻¹ 0 0)⁻¹ *
        (∑ index, (metricInBoundaryCoordinates center data point)⁻¹ 0 index *
          scalarDerivativeWithin center function point (spatialDirection index)) := by
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun other => (metricInBoundaryCoordinates center data other)⁻¹)
  have hregion : (extChartAt (𝓡∂ 3) center.val).target ∈
      𝓝[{other : SpatialPoint | 0 ≤ other 0}] point := by
    simpa only [range_modelWithCornersEuclideanHalfSpace] using
      (extChartAt_target_mem_nhdsWithin_of_mem hpoint)
  have hregular : ContDiffAt ℝ ∞ coefficient point :=
    BoundaryShear.boundaryCoefficient_contDiffAt 0 hzero hregion
      (fun row column => inverseMetricInBoundaryCoordinates_entry_contDiffOn center data row column point hpoint)
      (metricInBoundaryCoordinates_posDef center data hpoint).inv.diag_pos
  have hfixed := BoundaryShear.shearMap_fix_interface 0 coefficient point hzero
  have htarget : BoundaryShear.shearMap 0 coefficient point ∈
      (extChartAt (𝓡∂ 3) center.val).target := by rwa [hfixed]
  have hfunction' : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function
      (shearParametrization center coefficient point) := by
    simpa only [shearParametrization, Function.comp_apply, hfixed] using hfunction
  change fderivWithin ℝ (function ∘ shearParametrization center coefficient)
      (range (𝓡∂ 3)) point (spatialDirection 0) = _
  rw [shearScalar_fderivWithin center coefficient (BoundaryShear.boundaryCoefficient_normal 0 _)
    function (extChartAt_target_subset_range center.val hpoint)
    (hregular.differentiableAt (by simp)) htarget hfunction', ContinuousLinearMap.comp_apply, hfixed]
  exact BoundaryShear.scalarDerivative_shear_normal 0 _ hzero
    (metricInBoundaryCoordinates_posDef center data hpoint).inv.diag_pos
    (metricInBoundaryCoordinates_posDef center data hpoint).inv.isHermitian.isSymm
    (scalarDerivativeWithin center function point)

theorem shearedScalar_normalDerivative_eq_zero_of_neumann
    (center : BoundaryPoint M) (data : SmoothInitialData M) (function : M → ℝ)
    (point : BoundaryPoint M)
    (hsource : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point.val)
    (hneumann : mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = 0) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun other => (metricInBoundaryCoordinates center data other)⁻¹)
    fderivWithin ℝ (function ∘ shearParametrization center coefficient)
      (range (𝓡∂ 3)) ((extChartAt (𝓡∂ 3) center.val) point.val) (spatialDirection 0) = 0 := by
  let coordinate := (extChartAt (𝓡∂ 3) center.val) point.val
  have hsource' : point.val ∈ (extChartAt (𝓡∂ 3) center.val).source := by
    simpa only [extChartAt_source] using hsource
  have htarget := (extChartAt (𝓡∂ 3) center.val).map_source hsource'
  have hfunction' : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function
      ((extChartAt (𝓡∂ 3) center.val).symm coordinate) := by
    simpa only [coordinate, (extChartAt (𝓡∂ 3) center.val).left_inv hsource'] using hfunction
  have hflux : scalarFlux center data function coordinate 0 = 0 := by
    exact (scalarFlux_normal_eq_zero_iff center data function point hsource hfunction).mpr hneumann
  have hderivative : scalarDerivativeWithin center function coordinate =
      fderivWithin ℝ (function ∘ (extChartAt (𝓡∂ 3) center.val).symm)
        (range (𝓡∂ 3)) coordinate :=
    scalarDerivativeWithin_eq_fderivWithin center function htarget hfunction'
      (Subset.rfl : range (𝓡∂ 3) ⊆ range (𝓡∂ 3))
      ((𝓡∂ 3).uniqueDiffOn coordinate (extChartAt_target_subset_range center.val htarget))
  have hsum : (∑ index, (metricInBoundaryCoordinates center data coordinate)⁻¹ 0 index *
      scalarDerivativeWithin center function coordinate (spatialDirection index)) = 0 := by
    have hdensity : Real.sqrt (metricInBoundaryCoordinates center data coordinate).det ≠ 0 :=
      (Real.sqrt_pos.mpr (metricInBoundaryCoordinates_posDef center data htarget).det_pos).ne'
    have hfluxFormula : scalarFlux center data function coordinate 0 =
        Real.sqrt (metricInBoundaryCoordinates center data coordinate).det *
          (∑ index, (metricInBoundaryCoordinates center data coordinate)⁻¹ 0 index *
            scalarDerivativeWithin center function coordinate (spatialDirection index)) := by
      simp only [scalarFlux, laplacianFluxVectorWithin, weightedInverseMetric, partialDerivativeWithin,
        hderivative, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [hfluxFormula] at hflux
    exact (mul_eq_zero.mp hflux).resolve_left hdensity
  change fderivWithin ℝ (function ∘ shearParametrization center
      (BoundaryShear.boundaryCoefficient 0
        (fun other => (metricInBoundaryCoordinates center data other)⁻¹)))
    (range (𝓡∂ 3)) coordinate (spatialDirection 0) = 0
  rw [shearedScalar_normalDerivative center data function (point := coordinate) htarget
    (height_on_boundary center point hsource) hfunction', hsum, mul_zero]

end JSPPenrose.BoundaryPoint
