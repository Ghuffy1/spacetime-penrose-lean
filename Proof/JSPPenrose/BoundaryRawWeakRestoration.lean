module

public import JSPPenrose.HalfSpaceBoundaryFlux
public import JSPPenrose.ArbitraryScaleHalfSpaceWeakLimit

/-!
Restoration of the nonhomogeneous boundary condition after adding back
the fixed smooth lift. The corrected limit supplies the interior weak
identity, and the lift supplies its classical boundary flux.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold Matrix MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

namespace JSPPenrose

namespace BoundaryShear

theorem shearJacobian_zero_det (coefficient : SpatialIndex → ℝ) (hnormal : coefficient 0 = 0) :
    (shearJacobian 0 coefficient).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [shearJacobian, shearRankOne, Matrix.vecMulVec_apply, hnormal]

theorem pulledBackMetric_det_interface_zero
    (coefficient : SpatialPoint → SpatialPoint) (metric : TensorField)
    {point : SpatialPoint} (hpoint : point 0 = 0) (hnormal : coefficient point 0 = 0) :
    (pulledBackMetric 0 coefficient metric point).det = (metric point).det := by
  unfold pulledBackMetric
  rw [derivativeMatrix_shearDerivative_interface 0 coefficient hpoint,
    shearMap_fix_interface 0 coefficient point hpoint]
  simp only [Matrix.det_mul, Matrix.det_transpose,
    shearJacobian_zero_det _ hnormal, one_mul, mul_one]

end BoundaryShear

namespace BoundaryPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The boundary measure density in the original, and hence the sheared, tangential coordinates. -/
def coordinateBoundaryDensity (center : BoundaryPoint M) (data : SmoothInitialData M)
    (point : SpatialPoint) : ℝ :=
  Real.sqrt (metricInBoundaryCoordinates center data point).det *
    Real.sqrt ((metricInBoundaryCoordinates center data point)⁻¹ 0 0)

theorem sheared_laplacianFlux_normal_eq_scalarFlux
    (center : BoundaryPoint M) (data : SmoothInitialData M) (function : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (hzero : point 0 = 0)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function
      ((extChartAt (𝓡∂ 3) center.val).symm point)) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun other => (metricInBoundaryCoordinates center data other)⁻¹)
    let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
    laplacianFluxVectorWithin metric (range (𝓡∂ 3))
      (function ∘ shearParametrization center coefficient) point 0 =
      scalarFlux center data function point 0 := by
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun other => (metricInBoundaryCoordinates center data other)⁻¹)
  let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
  change laplacianFluxVectorWithin metric (range (𝓡∂ 3))
    (function ∘ shearParametrization center coefficient) point 0 =
      scalarFlux center data function point 0
  have hpositive := metricInBoundaryCoordinates_posDef center data hpoint
  have hcoefficient : (fun index => coefficient point index) =
      BoundaryShear.orthogonalizingCoefficient 0 (metricInBoundaryCoordinates center data point)⁻¹ := by
    funext index
    simp only [coefficient, BoundaryShear.boundaryCoefficient, PiLp.toLp_apply,
      BoundaryShear.normalProjection_fix 0 hzero]
  have hinverse : (metric point)⁻¹ 0 0 = (metricInBoundaryCoordinates center data point)⁻¹ 0 0 := by
    dsimp only [metric]
    rw [BoundaryShear.pulledBackMetric_inverse_interface 0 coefficient
      (metricInBoundaryCoordinates center data) hzero (BoundaryShear.boundaryCoefficient_normal 0 _ _),
      hcoefficient, BoundaryShear.transformedInverse_normal_normal]
  have hmixed (index : SpatialIndex) (hindex : index ≠ 0) : (metric point)⁻¹ 0 index = 0 :=
    (BoundaryShear.actual_pulledBackMetric_inverse_mixed_zero 0
      (metricInBoundaryCoordinates center data) hzero hpositive).2 index hindex
  have hdensity : Real.sqrt (metric point).det =
      Real.sqrt (metricInBoundaryCoordinates center data point).det := by
    rw [BoundaryShear.pulledBackMetric_det_interface_zero coefficient
      (metricInBoundaryCoordinates center data) hzero (BoundaryShear.boundaryCoefficient_normal 0 _ _)]
  have hderivative := scalarDerivativeWithin_eq_fderivWithin center function hpoint hfunction
    (Subset.rfl : range (𝓡∂ 3) ⊆ range (𝓡∂ 3))
    ((𝓡∂ 3).uniqueDiffOn point (extChartAt_target_subset_range center.val hpoint))
  have hnormal := shearedScalar_normalDerivative center data function hpoint hzero hfunction
  have hflux :
      laplacianFluxVectorWithin metric (range (𝓡∂ 3))
          (function ∘ shearParametrization center coefficient) point 0 =
        Real.sqrt (metric point).det * (metric point)⁻¹ 0 0 *
          partialDerivativeWithin (range (𝓡∂ 3)) 0
            (function ∘ shearParametrization center coefficient) point := by
    unfold laplacianFluxVectorWithin
    rw [Finset.sum_eq_single 0]
    · simp only [weightedInverseMetric, Matrix.smul_apply, smul_eq_mul]
    · intro index _ hindex
      simp only [weightedInverseMetric, Matrix.smul_apply, smul_eq_mul,
        hmixed index hindex, mul_zero, zero_mul]
    · intro hnot
      exact (hnot (Finset.mem_univ 0)).elim
  rw [hflux, hdensity, hinverse]
  change Real.sqrt (metricInBoundaryCoordinates center data point).det *
      (metricInBoundaryCoordinates center data point)⁻¹ 0 0 *
      fderivWithin ℝ (function ∘ shearParametrization center coefficient)
        (range (𝓡∂ 3)) point (spatialDirection 0) = _
  rw [hnormal]
  have hcancel : (metricInBoundaryCoordinates center data point)⁻¹ 0 0 *
      ((metricInBoundaryCoordinates center data point)⁻¹ 0 0)⁻¹ = 1 :=
    mul_inv_cancel₀ hpositive.inv.diag_pos.ne'
  calc
    _ = Real.sqrt (metricInBoundaryCoordinates center data point).det *
        ((metricInBoundaryCoordinates center data point)⁻¹ 0 0 *
          ((metricInBoundaryCoordinates center data point)⁻¹ 0 0)⁻¹) *
        (∑ index, (metricInBoundaryCoordinates center data point)⁻¹ 0 index *
          scalarDerivativeWithin center function point (spatialDirection index)) := by ring
    _ = Real.sqrt (metricInBoundaryCoordinates center data point).det *
        (∑ index, (metricInBoundaryCoordinates center data point)⁻¹ 0 index *
          scalarDerivativeWithin center function point (spatialDirection index)) := by
      rw [hcancel, mul_one]
    _ = scalarFlux center data function point 0 := by
      simp only [scalarFlux, laplacianFluxVectorWithin, weightedInverseMetric,
        partialDerivativeWithin, ← hderivative, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_assoc]

theorem sheared_laplacianFlux_normal
    (center : BoundaryPoint M) (data : SmoothInitialData M) (function : M → ℝ)
    (point : BoundaryPoint M)
    (hpoint : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point.val) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun other => (metricInBoundaryCoordinates center data other)⁻¹)
    let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
    laplacianFluxVectorWithin metric (range (𝓡∂ 3))
      (function ∘ shearParametrization center coefficient)
      ((extChartAt (𝓡∂ 3) center.val) point.val) 0 =
      coordinateBoundaryDensity center data ((extChartAt (𝓡∂ 3) center.val) point.val) *
        mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) := by
  have hsource : point.val ∈ (extChartAt (𝓡∂ 3) center.val).source := by
    simpa only [extChartAt_source] using hpoint
  have htarget := (extChartAt (𝓡∂ 3) center.val).map_source hsource
  have hfunction' : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function
      ((extChartAt (𝓡∂ 3) center.val).symm
        ((extChartAt (𝓡∂ 3) center.val) point.val)) := by
    rwa [(extChartAt (𝓡∂ 3) center.val).left_inv hsource]
  have hflux := sheared_laplacianFlux_normal_eq_scalarFlux center data function htarget
    (height_on_boundary center point hpoint) hfunction'
  exact hflux.trans (by
    simpa only [coordinateBoundaryDensity, scalarFluxNormalFactor_eq center data point hpoint] using
      scalarFlux_normal center data function point hpoint hfunction)

theorem integral_sheared_scalar_equation_with_flux
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0
        (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hforward : ContDiffOn ℝ ∞ change change.source)
    (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hcoefficient : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3))
      (extChartAt (𝓡∂ 3) center.val).target)
    (function source : M → ℝ) (test : SpatialPoint → ℝ)
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (hsource : ∀ point ∈ tsupport test, 0 ≤ point 0 → point ∈ change.source)
    (hfunction : ∀ point ∈ tsupport test, 0 ≤ point 0 →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function
        (shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))
    (hequation : ∀ point ∈ tsupport test, 0 < point 0 →
      -data.laplacian function (shearParametrization center (BoundaryShear.boundaryCoefficient 0
        (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point) =
        source (shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point)) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
    let scalar := function ∘ shearParametrization center coefficient
    let rhs := source ∘ shearParametrization center coefficient
    Integrable (fun point : Fin 2 → ℝ =>
      test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) *
        laplacianFluxVectorWithin metric (range (𝓡∂ 3)) scalar
          (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) 0) volume ∧
    IntegrableOn (fun point =>
      (∑ column, (∑ row, weightedInverseMetric metric point column row *
        partialDerivative row scalar point) * partialDerivative column test point) -
        (Real.sqrt (metric point).det * rhs point) * test point)
      {point : SpatialPoint | 0 < point 0} volume ∧
      (∫ point in {point : SpatialPoint | 0 < point 0},
        (∑ column, (∑ row, weightedInverseMetric metric point column row *
          partialDerivative row scalar point) * partialDerivative column test point) -
          (Real.sqrt (metric point).det * rhs point) * test point) =
        -(∫ point : Fin 2 → ℝ,
          test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) *
            laplacianFluxVectorWithin metric (range (𝓡∂ 3)) scalar
              (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) 0) := by
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
  let scalar := function ∘ shearParametrization center coefficient
  let rhs := source ∘ shearParametrization center coefficient
  have hregular (point : SpatialPoint) (hpoint : point ∈ change.source) :
      ContDiffAt ℝ ∞ coefficient point :=
    (hcoefficient point hpoint).contDiffAt (change.open_source.mem_nhds hpoint)
  have htarget (point : SpatialPoint) (hpoint : point ∈ tsupport test) (hnonnegative : 0 ≤ point 0) :
      BoundaryShear.shearMap 0 coefficient point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
    rw [← hformula]
    apply hmaps
    refine ⟨hsource point hpoint hnonnegative, ?_⟩
    rwa [range_modelWithCornersEuclideanHalfSpace]
  have hmetric (point : SpatialPoint) (hpoint : point ∈ tsupport test) (hnonnegative : 0 ≤ point 0) :
      ContDiffWithinAt ℝ ∞ metric (range (𝓡∂ 3)) point :=
    pulledBackBoundaryMetric_contDiffWithinAt center data coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) (hregular point (hsource point hpoint hnonnegative))
      (htarget point hpoint hnonnegative)
  have hscalar (point : SpatialPoint) (hpoint : point ∈ tsupport test) (hnonnegative : 0 ≤ point 0) :
      ContDiffWithinAt ℝ 2 scalar (range (𝓡∂ 3)) point :=
    shearScalar_contDiffWithinAt_two center coefficient (BoundaryShear.boundaryCoefficient_normal 0 _)
      function (hregular point (hsource point hpoint hnonnegative))
      (htarget point hpoint hnonnegative) (hfunction point hpoint hnonnegative)
  have hdet (point : SpatialPoint) (hpoint : point ∈ tsupport test) (hnonnegative : 0 ≤ point 0) :
      0 < (metric point).det := by
    have hinjective := BoundaryShear.shearDerivative_injective_of_chart coefficient change hformula
      hforward hinverse (hsource point hpoint hnonnegative)
      ((hregular point (hsource point hpoint hnonnegative)).differentiableAt (by simp))
    exact (pulledBackBoundaryMetric_posDef center data coefficient
      (htarget point hpoint hnonnegative) hinjective).det_pos
  have hsymmetric (point : SpatialPoint) (row column : SpatialIndex) :
      metric point row column = metric point column row := by
    have hold : (metricInBoundaryCoordinates center data
        (BoundaryShear.shearMap 0 coefficient point)).IsSymm := by
      ext first second
      exact data.metric.symm _ _ _
    exact (BoundaryShear.pulledBackMetric_isSymm 0 coefficient
      (metricInBoundaryCoordinates center data) point hold).apply column row
  have hcoordinateEquation (point : SpatialPoint) (hpoint : point ∈ tsupport test)
      (hpositive : 0 < point 0) : -coordinateLaplacian metric scalar point = rhs point := by
    have hpointInterior : point ∈
        ((interiorSmoothCoordinateChart center.val).changeCoordinates change hforward hinverse).chart.target := by
      refine ⟨hsource point hpoint hpositive.le, ?_⟩
      apply mem_interior_target center
      · change change point ∈ (extChartAt (𝓡∂ 3) center.val).target
        rw [hformula]
        exact htarget point hpoint hpositive.le
      · rw [interior_range_modelWithCornersEuclideanHalfSpace]
        change 0 < change point 0
        rw [hformula, BoundaryShear.shearMap_normal 0 coefficient
          (BoundaryShear.boundaryCoefficient_normal 0 _)]
        exact hpositive
    have hlaplacian := shearedInterior_laplacian center data coefficient change hformula
      hforward hinverse hcoefficient function hpointInterior (hfunction point hpoint hpositive.le)
    change -coordinateLaplacian
      (BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data))
      (function ∘ shearParametrization center coefficient) point =
      source (shearParametrization center coefficient point)
    rw [← hlaplacian]
    exact hequation point hpoint hpositive
  exact integral_halfSpace_coordinate_residual_with_flux metric scalar rhs test htest hsupport
    hmetric hscalar hdet hsymmetric hcoordinateEquation


theorem restore_sheared_scalar_weak_residual
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0
        (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hforward : ContDiffOn ℝ ∞ change change.source)
    (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hcoefficient : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3))
      (extChartAt (𝓡∂ 3) center.val).target)
    (corrected drift regularizer forcing lift : M → ℝ) (scale : ℝ)
    (hcorrected : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 corrected)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ (⊤ : ℕ∞) test)
    (hsupport : HasCompactSupport test)
    (hsource : ∀ point ∈ tsupport test, 0 ≤ point 0 → point ∈ change.source)
    (hcorrectedResidual :
      let coefficient := BoundaryShear.boundaryCoefficient 0
        (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
      let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
      let scalar := corrected ∘ shearParametrization center coefficient
      let source := liftedShearedSource center data coefficient corrected drift regularizer forcing lift scale
      IntegrableOn (coordinateWeakResidual
        (fun point row column => weightedInverseMetric metric point column row)
        (fun direction => partialD direction scalar) source test) (NeumannReflection.upperHalfSpace (0 : SpatialIndex)) volume ∧
      (∫ point in NeumannReflection.upperHalfSpace (0 : SpatialIndex), coordinateWeakResidual
        (fun point row column => weightedInverseMetric metric point column row)
        (fun direction => partialD direction scalar) source test point) = 0) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
    let parametrization := shearParametrization center coefficient
    let raw := fun point => corrected point + scale * lift point
    let rawSource := fun point => Real.sqrt (metric point).det *
      data.regularizedLaplacianSource raw drift
        (fun other => scale * regularizer other) (fun other => scale * forcing other)
        (parametrization point)
    Integrable (fun point : Fin 2 → ℝ =>
      test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) *
        coordinateBoundaryDensity center data (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point)) volume ∧
    IntegrableOn (coordinateWeakResidual
      (fun point row column => weightedInverseMetric metric point column row)
      (fun direction => partialD direction (raw ∘ parametrization)) rawSource test)
      (NeumannReflection.upperHalfSpace (0 : SpatialIndex)) volume ∧
    (∫ point in NeumannReflection.upperHalfSpace (0 : SpatialIndex), coordinateWeakResidual
      (fun point row column => weightedInverseMetric metric point column row)
      (fun direction => partialD direction (raw ∘ parametrization)) rawSource test point) =
      scale * ∫ point : Fin 2 → ℝ,
        test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) *
          coordinateBoundaryDensity center data (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) := by
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
  let parametrization := shearParametrization center coefficient
  let principal := fun point row column => weightedInverseMetric metric point column row
  let scalar := corrected ∘ parametrization
  let liftScalar := lift ∘ parametrization
  let raw := fun point => corrected point + scale * lift point
  let rawScalar := raw ∘ parametrization
  let rawSource := fun point => Real.sqrt (metric point).det *
    data.regularizedLaplacianSource raw drift
      (fun other => scale * regularizer other) (fun other => scale * forcing other)
      (parametrization point)
  let correctedSource := liftedShearedSource center data coefficient
    corrected drift regularizer forcing lift scale
  let liftSource := fun point => Real.sqrt (metric point).det *
    (-data.laplacian lift (parametrization point))
  let correctedResidual := coordinateWeakResidual principal (fun direction => partialD direction scalar)
    correctedSource test
  let liftResidual := coordinateWeakResidual principal (fun direction => partialD direction liftScalar)
    liftSource test
  let rawResidual := coordinateWeakResidual principal (fun direction => partialD direction rawScalar)
    rawSource test
  let boundaryFlux := fun point : Fin 2 → ℝ =>
    test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) *
      laplacianFluxVectorWithin metric (range (𝓡∂ 3)) liftScalar
        (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) 0
  let boundaryDensity := fun point : Fin 2 → ℝ =>
    test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) *
      coordinateBoundaryDensity center data (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point)
  change Integrable boundaryDensity volume ∧
    IntegrableOn rawResidual (NeumannReflection.upperHalfSpace (0 : SpatialIndex)) volume ∧
    (∫ point in NeumannReflection.upperHalfSpace (0 : SpatialIndex), rawResidual point) =
      scale * ∫ point, boundaryDensity point
  have hregular (point : SpatialPoint) (hpoint : point ∈ tsupport test) (hnonnegative : 0 ≤ point 0) :
      ContDiffAt ℝ ∞ coefficient point :=
    (hcoefficient point (hsource point hpoint hnonnegative)).contDiffAt
      (change.open_source.mem_nhds (hsource point hpoint hnonnegative))
  have htarget (point : SpatialPoint) (hpoint : point ∈ tsupport test) (hnonnegative : 0 ≤ point 0) :
      BoundaryShear.shearMap 0 coefficient point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
    rw [← hformula]
    apply hmaps
    refine ⟨hsource point hpoint hnonnegative, ?_⟩
    rwa [range_modelWithCornersEuclideanHalfSpace]
  obtain ⟨hboundaryFluxIntegrable, hliftResidualIntegrable, hliftIntegral⟩ :=
    integral_sheared_scalar_equation_with_flux center data change hformula hforward hinverse
      hcoefficient hmaps lift (fun point => -data.laplacian lift point) test
      (htest.of_le (by simp)) hsupport hsource
      (fun _ _ _ => (hlift.contMDiffAt).of_le (by simp))
      (fun _ _ _ => rfl)
  change Integrable boundaryFlux volume at hboundaryFluxIntegrable
  have hliftIntegrable :
      IntegrableOn liftResidual (NeumannReflection.upperHalfSpace (0 : SpatialIndex)) volume := by
    change IntegrableOn
      (fun point => (∑ column, (∑ row, principal point row column * partialD row liftScalar point) *
        partialD column test point) - liftSource point * test point)
      (NeumannReflection.upperHalfSpace (0 : SpatialIndex)) volume
    simpa only [liftResidual, coordinateWeakResidual, principal, liftSource, liftScalar,
      parametrization, coefficient, metric, Function.comp_apply, partialD_eq_partialDerivative,
      NeumannReflection.upperHalfSpace] using hliftResidualIntegrable
  have hliftIntegral' :
      (∫ point in NeumannReflection.upperHalfSpace (0 : SpatialIndex), liftResidual point) =
        -(∫ point, boundaryFlux point) := by
    simpa only [liftResidual, coordinateWeakResidual, principal, liftSource, liftScalar,
      parametrization, Function.comp_apply, partialD_eq_partialDerivative,
      NeumannReflection.upperHalfSpace, boundaryFlux] using hliftIntegral
  have hboundaryEquality : boundaryFlux = fun point => -boundaryDensity point := by
    funext planePoint
    let coordinate := HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 planePoint
    have hzero : coordinate 0 = 0 :=
      HalfSpaceClassicalWeakForm.spatialBoundaryPoint_normal 0 planePoint
    by_cases hsupportPoint : coordinate ∈ tsupport test
    · have htargetPoint : coordinate ∈ (extChartAt (𝓡∂ 3) center.val).target := by
        have h := htarget coordinate hsupportPoint hzero.ge
        rwa [BoundaryShear.shearMap_fix_interface 0 coefficient coordinate hzero] at h
      let point : BoundaryPoint M :=
        ⟨(extChartAt (𝓡∂ 3) center.val).symm coordinate,
          inverse_coordinate_mem_boundary center htargetPoint hzero⟩
      have hpointSource : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source := by
        simpa only [extChartAt_source] using
          (extChartAt (𝓡∂ 3) center.val).map_target htargetPoint
      have hchartPoint : (extChartAt (𝓡∂ 3) center.val) point.val = coordinate :=
        (extChartAt (𝓡∂ 3) center.val).right_inv htargetPoint
      have hflux := sheared_laplacianFlux_normal center data lift point hpointSource
        (hlift.mdifferentiableAt (by simp))
      change laplacianFluxVectorWithin metric (range (𝓡∂ 3)) liftScalar
          ((extChartAt (𝓡∂ 3) center.val) point.val) 0 =
        coordinateBoundaryDensity center data ((extChartAt (𝓡∂ 3) center.val) point.val) *
          mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) at hflux
      rw [hchartPoint, hliftNeumann point, mul_neg, mul_one] at hflux
      change test coordinate * laplacianFluxVectorWithin metric (range (𝓡∂ 3)) liftScalar coordinate 0 =
        -(test coordinate * coordinateBoundaryDensity center data coordinate)
      rw [hflux]
      ring
    · have htestZero : test coordinate = 0 := image_eq_zero_of_notMem_tsupport hsupportPoint
      change test coordinate * _ = -(test coordinate * _)
      rw [htestZero, zero_mul, zero_mul, neg_zero]
  have hboundaryIntegrable : Integrable boundaryDensity volume := by
    have hnegative := hboundaryFluxIntegrable.neg
    change Integrable (fun point => -boundaryFlux point) volume at hnegative
    simpa only [hboundaryEquality, neg_neg] using hnegative
  rw [hboundaryEquality, integral_neg, neg_neg] at hliftIntegral'
  have hcorrectedIntegrable :
      IntegrableOn correctedResidual (NeumannReflection.upperHalfSpace (0 : SpatialIndex)) volume :=
    hcorrectedResidual.1
  have hcorrectedIntegral :
      (∫ point in NeumannReflection.upperHalfSpace (0 : SpatialIndex), correctedResidual point) = 0 :=
    hcorrectedResidual.2
  have hrawEquality (point : SpatialPoint)
      (hpoint : point ∈ NeumannReflection.upperHalfSpace (0 : SpatialIndex)) :
      rawResidual point = correctedResidual point + scale * liftResidual point := by
    by_cases hsupportPoint : point ∈ tsupport test
    · have hpositive : 0 < point 0 := hpoint
      have hneighborhood := modelHalfSpace_mem_nhds_of_positive hpositive
      have hscalar : DifferentiableAt ℝ scalar point :=
        ((shearScalar_contDiffWithinAt_one center coefficient
          (BoundaryShear.boundaryCoefficient_normal 0 _) corrected
          (hregular point hsupportPoint hpositive.le) (htarget point hsupportPoint hpositive.le)
          hcorrected.contMDiffAt).contDiffAt hneighborhood).differentiableAt one_ne_zero
      have hliftScalar : DifferentiableAt ℝ liftScalar point :=
        ((shearScalar_contDiffWithinAt_two center coefficient
          (BoundaryShear.boundaryCoefficient_normal 0 _) lift
          (hregular point hsupportPoint hpositive.le) (htarget point hsupportPoint hpositive.le)
          ((hlift.contMDiffAt).of_le (by simp))).contDiffAt hneighborhood).differentiableAt (by norm_num)
      have hpartial (direction : SpatialIndex) :
          partialD direction rawScalar point =
            partialD direction scalar point + scale * partialD direction liftScalar point := by
        change partialD direction (fun other => scalar other + scale * liftScalar other) point = _
        simp only [partialD, fderiv_fun_add hscalar (hliftScalar.const_mul scale),
          fderiv_const_mul hliftScalar scale, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      have hinner (column : SpatialIndex) :
          (∑ row, principal point row column * partialD row rawScalar point) =
            (∑ row, principal point row column * partialD row scalar point) +
              scale * (∑ row, principal point row column * partialD row liftScalar point) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro row _
        rw [hpartial]
        ring
      have hpairing :
          (∑ column, (∑ row, principal point row column * partialD row rawScalar point) *
            partialD column test point) =
          (∑ column, (∑ row, principal point row column * partialD row scalar point) *
            partialD column test point) +
            scale * (∑ column, (∑ row, principal point row column * partialD row liftScalar point) *
              partialD column test point) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro column _
        rw [hinner]
        ring
      have hsourceEquality : correctedSource point = rawSource point - scale * liftSource point := by
        dsimp only [correctedSource, rawSource, liftSource, liftedShearedSource,
          raw, parametrization]
        ring
      dsimp only [rawResidual, correctedResidual, liftResidual, coordinateWeakResidual]
      rw [hpairing, hsourceEquality]
      ring
    · rw [show rawResidual point = 0 from coordinateWeakResidual_eq_zero_off_support
          principal _ rawSource test hsupportPoint,
        show correctedResidual point = 0 from coordinateWeakResidual_eq_zero_off_support
          principal _ correctedSource test hsupportPoint,
        show liftResidual point = 0 from coordinateWeakResidual_eq_zero_off_support
          principal _ liftSource test hsupportPoint,
        mul_zero, add_zero]
  have hmeasurable : MeasurableSet (NeumannReflection.upperHalfSpace (0 : SpatialIndex)) :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous).measurableSet
  have hsumIntegrable : IntegrableOn
      (fun point => correctedResidual point + scale * liftResidual point)
      (NeumannReflection.upperHalfSpace (0 : SpatialIndex)) volume :=
    hcorrectedIntegrable.add (hliftIntegrable.const_mul scale)
  have hrawIntegrable : IntegrableOn rawResidual
      (NeumannReflection.upperHalfSpace (0 : SpatialIndex)) volume :=
    hsumIntegrable.congr_fun (fun point hpoint => (hrawEquality point hpoint).symm) hmeasurable
  refine ⟨hboundaryIntegrable, hrawIntegrable, ?_⟩
  rw [setIntegral_congr_fun hmeasurable hrawEquality,
    integral_add hcorrectedIntegrable (hliftIntegrable.const_mul scale),
    integral_const_mul, hcorrectedIntegral, hliftIntegral', zero_add]


theorem restored_sheared_halfSpace_residual_of_C1_limit_at_scale
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0
        (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hforward : ContDiffOn ℝ ∞ change change.source) (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hcoefficient : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3))
      (extChartAt (𝓡∂ 3) center.val).target)
    (base : SpatialPoint) (hbase : base 0 = 0) {radius : ℝ} (hradius : 0 < radius)
    (hpatch : Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0} ⊆ change.source)
    (sequence : ℕ → M → ℝ) (limit : M → ℝ)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (scales : ℕ → ℝ) (limitScale : ℝ) (hscales : Tendsto scales atTop (𝓝 limitScale))
    (hsequence : ∀ᶠ index in atTop, ∀ point ∈
      Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0},
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index)
        (shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))
    (hlimitIntrinsic : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 limit)
    (hlimit : ContDiffOn ℝ 1
      (limit ∘ shearParametrization center (BoundaryShear.boundaryCoefficient 0
        (fun other => (metricInBoundaryCoordinates center data other)⁻¹)))
      (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hderivatives : TendstoUniformlyOn
      (fun index => fderivWithin ℝ
        (sequence index ∘ shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)))
        (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
      (fderivWithin ℝ
        (limit ∘ shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)))
        (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
      atTop (Metric.closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point 0}))
    (hequation : ∀ᶠ index in atTop, ∀ point ∈ Metric.ball base radius, 0 < point 0 →
      -data.laplacian (sequence index) (shearParametrization center (BoundaryShear.boundaryCoefficient 0
        (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point) =
        data.regularizedLaplacianSource (fun other => sequence index other + scales index * lift other)
          drift (fun other => scales index * regularizer other) (fun other => scales index * forcing other)
          (shearParametrization center (BoundaryShear.boundaryCoefficient 0
            (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point) +
        scales index * data.laplacian lift (shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))
    (hneumann : ∀ᶠ index in atTop, ∀ point : BoundaryPoint M,
      point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source →
      (extChartAt (𝓡∂ 3) center.val) point.val ∈ Metric.ball base radius →
        mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = 0)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
    let parametrization := shearParametrization center coefficient
    let raw := fun point => limit point + limitScale * lift point
    let source := fun point => Real.sqrt (metric point).det *
      data.regularizedLaplacianSource raw drift
        (fun other => limitScale * regularizer other) (fun other => limitScale * forcing other)
        (parametrization point)
    ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
      tsupport test ⊆ Metric.ball base radius →
      Integrable (fun point : Fin 2 → ℝ =>
        test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) *
          coordinateBoundaryDensity center data (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point)) volume ∧
      IntegrableOn (coordinateWeakResidual
        (fun point row column => weightedInverseMetric metric point column row)
        (fun direction => partialD direction (raw ∘ parametrization)) source test)
        (NeumannReflection.upperHalfSpace (0 : SpatialIndex)) volume ∧
      (∫ point in NeumannReflection.upperHalfSpace (0 : SpatialIndex), coordinateWeakResidual
        (fun point row column => weightedInverseMetric metric point column row)
        (fun direction => partialD direction (raw ∘ parametrization)) source test point) =
        limitScale * ∫ point : Fin 2 → ℝ,
          test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) *
            coordinateBoundaryDensity center data (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) := by
  have hcorrected := lifted_sheared_halfSpace_residual_of_C1_limit_at_scale
    center data change hformula hforward hinverse hcoefficient hmaps base hbase hradius hpatch
    sequence limit drift regularizer forcing lift hdrift hregularizer hforcing hlift
    scales limitScale hscales hsequence hlimitIntrinsic hlimit hderivatives hequation hneumann
  dsimp only
  intro test htest hsupport hsupportBall
  exact restore_sheared_scalar_weak_residual center data change hformula hforward hinverse
    hcoefficient hmaps limit drift regularizer forcing lift limitScale hlimitIntrinsic hlift hliftNeumann
    test htest hsupport
    (fun point hpoint hnonnegative =>
      hpatch ⟨Metric.ball_subset_closedBall (hsupportBall hpoint), hnonnegative⟩)
    (hcorrected test htest hsupport hsupportBall)

end BoundaryPoint

end JSPPenrose
