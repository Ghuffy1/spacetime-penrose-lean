module

public import JSPPenrose.GlobalScalarC2Limit
public import JSPPenrose.LiftedShearedSourceIdentity
public import JSPPenrose.LocalReflectedWeakSolution

/-!
Subtracting the fixed Neumann lift converts the actual boundary weak
residual into a homogeneous residual for the corrected scalar. The
shifted source retains the positive Laplacian-of-lift correction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryScalarPatch

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem corrected_residual_of_raw_boundary_residual
    {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    (radius : ℝ) (hradius : radius < patch.radius)
    (function coefficient regularizer forcing lift : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ (⊤ : ℕ∞) test)
    (hsupport : HasCompactSupport test) (hsubset : tsupport test ⊆ ball patch.base radius)
    (hraw :
      let source := fun point => Real.sqrt (patch.regularityMetric point).det *
        data.regularizedLaplacianSource function coefficient regularizer forcing
          (patch.coordinates.parametrization point)
      IntegrableOn (coordinateWeakResidual (transposedWeightedInverseMetric patch.regularityMetric)
        (fun direction => partialD direction (function ∘ patch.coordinates.parametrization)) source test)
        (upperHalfSpace (0 : SpatialIndex)) volume ∧
      (∫ point in upperHalfSpace (0 : SpatialIndex),
        coordinateWeakResidual (transposedWeightedInverseMetric patch.regularityMetric)
          (fun direction => partialD direction (function ∘ patch.coordinates.parametrization)) source test point) =
        ∫ coordinate : Fin 2 → ℝ,
          test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
            BoundaryPoint.coordinateBoundaryDensity patch.center data
              (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)) :
    let source := RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace 0)
      (fun point => (patch.regularityMetric point)⁻¹) (patch.regularityWeight coefficient)
      (regularizer ∘ patch.coordinates.parametrization) (patch.regularityForcing forcing lift)
      (lift ∘ patch.coordinates.parametrization) (patch.correctedScalar function lift) 1
    IntegrableOn (coordinateWeakResidual (transposedWeightedInverseMetric patch.regularityMetric)
      (fun direction => partialD direction (patch.correctedScalar function lift)) source test)
      (upperHalfSpace (0 : SpatialIndex)) volume ∧
    (∫ point in upperHalfSpace (0 : SpatialIndex),
      coordinateWeakResidual (transposedWeightedInverseMetric patch.regularityMetric)
        (fun direction => partialD direction (patch.correctedScalar function lift)) source test point) = 0 := by
  let parametrization := patch.coordinates.parametrization
  let metric := patch.regularityMetric
  let principal := transposedWeightedInverseMetric metric
  let corrected : M → ℝ := fun point => function point - lift point
  let rawSource := fun point => Real.sqrt (metric point).det *
    data.regularizedLaplacianSource function coefficient regularizer forcing (parametrization point)
  let liftSource := fun point => Real.sqrt (metric point).det * (-data.laplacian lift (parametrization point))
  let source := RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace 0)
    (fun point => (metric point)⁻¹) (patch.regularityWeight coefficient)
    (regularizer ∘ parametrization) (patch.regularityForcing forcing lift)
    (lift ∘ parametrization) (patch.correctedScalar function lift) 1
  let rawResidual := coordinateWeakResidual principal
    (fun direction => partialD direction (function ∘ parametrization)) rawSource test
  let liftResidual := coordinateWeakResidual principal
    (fun direction => partialD direction (lift ∘ parametrization)) liftSource test
  let correctedResidual := coordinateWeakResidual principal
    (fun direction => partialD direction (patch.correctedScalar function lift)) source test
  let boundaryFlux := fun coordinate : Fin 2 → ℝ =>
    test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
      laplacianFluxVectorWithin metric (range (𝓡∂ 3)) (lift ∘ parametrization)
        (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) 0
  let boundaryDensity := fun coordinate : Fin 2 → ℝ =>
    test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
      BoundaryPoint.coordinateBoundaryDensity patch.center data
        (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)
  have hcorrected : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 corrected :=
    hfunction.sub (hlift.of_le (by simp))
  have hrawFunction : (fun other => corrected other + (1 : ℝ) * lift other) = function := by
    funext other
    simp only [corrected, one_mul, sub_add_cancel]
  have hsourceDomain (point : SpatialPoint) (hpoint : point ∈ tsupport test) :
      point ∈ patch.change.source :=
    patch.closedBall_subset_source (closedBall_subset_closedBall patch.radius_le_outerRadius
      (ball_subset_closedBall (ball_subset_ball hradius.le (hsubset hpoint))))
  have htarget (point : SpatialPoint) (hpoint : point ∈ tsupport test)
      (hhalf : 0 ≤ point (0 : SpatialIndex)) :
      patch.change point ∈ (extChartAt (𝓡∂ 3) patch.center.val).target := by
    apply patch.maps_halfSpace
    refine ⟨hsourceDomain point hpoint, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ point (0 : SpatialIndex)
    exact hhalf
  obtain ⟨hboundaryFluxIntegrable, hliftResidualIntegrable, hliftIntegral⟩ :=
    BoundaryPoint.integral_sheared_scalar_equation_with_flux patch.center data patch.change
      patch.formula patch.forward_smooth patch.inverse_smooth patch.coefficient_smooth patch.maps_halfSpace
      lift (fun point => -data.laplacian lift point) test (htest.of_le (by simp)) hsupport
      (fun point hpoint _ => hsourceDomain point hpoint)
      (fun _ _ _ => (hlift.contMDiffAt).of_le (by simp)) (fun _ _ _ => rfl)
  change Integrable boundaryFlux volume at hboundaryFluxIntegrable
  have hliftIntegrable : IntegrableOn liftResidual (upperHalfSpace (0 : SpatialIndex)) volume := by
    change IntegrableOn liftResidual (upperHalfSpace (0 : SpatialIndex)) volume at hliftResidualIntegrable
    exact hliftResidualIntegrable
  have hliftIntegral' : (∫ point in upperHalfSpace (0 : SpatialIndex), liftResidual point) =
      -(∫ point, boundaryFlux point) := by
    simpa only [liftResidual, coordinateWeakResidual, principal, metric, liftSource, parametrization,
      transposedWeightedInverseMetric, BoundaryScalarPatch.regularityMetric,
      BoundaryScalarPatch.coefficient, BoundaryScalarPatch.coordinates,
      Function.comp_apply, Matrix.transpose_apply, partialD_eq_partialDerivative, upperHalfSpace, boundaryFlux]
      using hliftIntegral
  have hboundaryEquality : boundaryFlux = fun point => -boundaryDensity point := by
    funext coordinate
    let point := HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate
    have hzero : point (0 : SpatialIndex) = 0 :=
      HalfSpaceClassicalWeakForm.spatialBoundaryPoint_normal 0 coordinate
    by_cases hpoint : point ∈ tsupport test
    · have htargetPoint : point ∈ (extChartAt (𝓡∂ 3) patch.center.val).target := by
        have h := htarget point hpoint hzero.ge
        rw [patch.formula] at h
        change BoundaryShear.shearMap 0 patch.coefficient point ∈
          (extChartAt (𝓡∂ 3) patch.center.val).target at h
        rw [BoundaryShear.shearMap_fix_interface 0 patch.coefficient point hzero] at h
        exact h
      let actual : BoundaryPoint M :=
        ⟨(extChartAt (𝓡∂ 3) patch.center.val).symm point,
          BoundaryPoint.inverse_coordinate_mem_boundary patch.center htargetPoint hzero⟩
      have hactualSource : actual.val ∈ (chartAt (EuclideanHalfSpace 3) patch.center.val).source := by
        simpa only [extChartAt_source] using
          (extChartAt (𝓡∂ 3) patch.center.val).map_target htargetPoint
      have hcoordinate : extChartAt (𝓡∂ 3) patch.center.val actual.val = point :=
        (extChartAt (𝓡∂ 3) patch.center.val).right_inv htargetPoint
      have hflux := BoundaryPoint.sheared_laplacianFlux_normal patch.center data lift actual hactualSource
        (hlift.mdifferentiableAt (by simp))
      change laplacianFluxVectorWithin metric (range (𝓡∂ 3)) (lift ∘ parametrization)
        (extChartAt (𝓡∂ 3) patch.center.val actual.val) 0 =
        BoundaryPoint.coordinateBoundaryDensity patch.center data
          (extChartAt (𝓡∂ 3) patch.center.val actual.val) *
            mvfderiv (I := 𝓡∂ 3) lift actual.val (data.boundaryUnitNormal.value actual) at hflux
      rw [hcoordinate, hliftNeumann actual, mul_neg, mul_one] at hflux
      change test point * laplacianFluxVectorWithin metric (range (𝓡∂ 3)) (lift ∘ parametrization) point 0 =
        -(test point * BoundaryPoint.coordinateBoundaryDensity patch.center data point)
      rw [hflux]
      ring
    · have hzeroTest : test point = 0 := image_eq_zero_of_notMem_tsupport hpoint
      change test point * _ = -(test point * _)
      rw [hzeroTest, zero_mul, zero_mul, neg_zero]
  rw [hboundaryEquality, integral_neg, neg_neg] at hliftIntegral'
  have hresidualEqual (point : SpatialPoint) (hpoint : point ∈ upperHalfSpace (0 : SpatialIndex)) :
      correctedResidual point = rawResidual point - liftResidual point := by
    by_cases hsupportPoint : point ∈ tsupport test
    · have hpositive : 0 < point (0 : SpatialIndex) := hpoint
      have hball : point ∈ ball patch.base patch.radius := ball_subset_ball hradius.le (hsubset hsupportPoint)
      have hhalf : point ∈ closedUpperHalfSpace (0 : SpatialIndex) := hpositive.le
      have hrawDifferentiable : DifferentiableAt ℝ (function ∘ parametrization) point :=
        ((patch.scalar_contDiffWithinAt_of_contMDiff (by simp) function hfunction ⟨hball, hhalf⟩).contDiffAt
          (closedUpperHalfSpace_mem_nhds 0 hpositive)).differentiableAt one_ne_zero
      have hliftDifferentiable : DifferentiableAt ℝ (lift ∘ parametrization) point :=
        ((patch.scalar_contDiffWithinAt_of_contMDiff (by simp) lift (hlift.of_le (by simp))
          ⟨hball, hhalf⟩).contDiffAt (closedUpperHalfSpace_mem_nhds 0 hpositive)).differentiableAt one_ne_zero
      have hpartial (direction : SpatialIndex) : partialD direction (patch.correctedScalar function lift) point =
          partialD direction (function ∘ parametrization) point - partialD direction (lift ∘ parametrization) point := by
        change partialD direction (fun other => (function ∘ parametrization) other - (lift ∘ parametrization) other) point = _
        simp only [partialD, fderiv_fun_sub hrawDifferentiable hliftDifferentiable, _root_.sub_apply]
      have hsourceFormula : source point = rawSource point - liftSource point := by
        have hidentity := BoundaryPoint.liftedShearedSource_eq_shiftedWeightedCoordinateSourceWithin
          patch.center data patch.coefficient (BoundaryShear.boundaryCoefficient_normal 0 _)
          patch.change patch.formula patch.forward_smooth patch.inverse_smooth
          (closedUpperHalfSpace_mem_nhds 0 hpositive) (hsourceDomain point hsupportPoint) hpositive
          (((patch.coefficient_smooth point (hsourceDomain point hsupportPoint)).contDiffAt
            (patch.change.open_source.mem_nhds (hsourceDomain point hsupportPoint))).differentiableAt (by simp))
          (htarget point hsupportPoint hpositive.le) corrected coefficient regularizer forcing lift 1
          (hcorrected.mdifferentiableAt (by simp)) (hlift.mdifferentiableAt (by simp))
        change _ = source point at hidentity
        rw [← hidentity]
        dsimp only [BoundaryPoint.liftedShearedSource]
        rw [hrawFunction]
        simp only [one_mul, BoundaryScalarPatch.regularityMetric, metric,
          rawSource, liftSource, parametrization, BoundaryScalarPatch.coordinates]
        ring
      simp only [correctedResidual, rawResidual, liftResidual, coordinateWeakResidual, hpartial,
        hsourceFormula, mul_sub, Finset.sum_sub_distrib, sub_mul]
      ring
    · rw [show correctedResidual point = 0 from coordinateWeakResidual_eq_zero_off_support _ _ _ _ hsupportPoint,
        show rawResidual point = 0 from coordinateWeakResidual_eq_zero_off_support _ _ _ _ hsupportPoint,
        show liftResidual point = 0 from coordinateWeakResidual_eq_zero_off_support _ _ _ _ hsupportPoint]
      ring
  change IntegrableOn correctedResidual (upperHalfSpace (0 : SpatialIndex)) volume ∧
    (∫ point in upperHalfSpace (0 : SpatialIndex), correctedResidual point) = 0
  change IntegrableOn rawResidual (upperHalfSpace (0 : SpatialIndex)) volume ∧
    (∫ point in upperHalfSpace (0 : SpatialIndex), rawResidual point) = ∫ point, boundaryDensity point at hraw
  refine ⟨(hraw.1.sub hliftIntegrable).congr_fun (fun point hpoint => (hresidualEqual point hpoint).symm)
    (measurableSet_upperHalfSpace 0), ?_⟩
  rw [setIntegral_congr_fun (measurableSet_upperHalfSpace 0) hresidualEqual,
    integral_sub hraw.1 hliftIntegrable, hraw.2, hliftIntegral', sub_self]

end

end JSPPenrose.BoundaryScalarPatch
