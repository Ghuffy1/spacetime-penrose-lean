module

public import JSPPenrose.ShearedMetricRegularity
public import JSPPenrose.ShearedNeumannCondition
public import JSPPenrose.HalfSpaceClassicalWeakForm

/-!
The classical scalar equation in the orthogonalized boundary coordinates
has the half-space weak identity for its actual pulled-back metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold Matrix MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

namespace JSPPenrose

theorem modelHalfSpace_mem_nhds_of_positive {point : SpatialPoint}
    (hpositive : 0 < point 0) : range (𝓡∂ 3) ∈ 𝓝 point := by
  have hopen : IsOpen {other : SpatialPoint | 0 < other 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous
  apply mem_of_superset (hopen.mem_nhds hpositive)
  intro other hother
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact (show 0 < other 0 from hother).le

theorem integral_halfSpace_coordinate_equation_test
    (metric : TensorField) (function source test : SpatialPoint → ℝ)
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (hmetric : ∀ point ∈ tsupport test, 0 ≤ point 0 →
      ContDiffWithinAt ℝ ∞ metric (range (𝓡∂ 3)) point)
    (hfunction : ∀ point ∈ tsupport test, 0 ≤ point 0 →
      ContDiffWithinAt ℝ 2 function (range (𝓡∂ 3)) point)
    (hdet : ∀ point ∈ tsupport test, 0 ≤ point 0 → 0 < (metric point).det)
    (hsymmetric : ∀ point row column, metric point row column = metric point column row)
    (hmixed : ∀ point ∈ tsupport test, point 0 = 0 → ∀ index, index ≠ 0 →
      (metric point)⁻¹ 0 index = 0)
    (hnormal : ∀ point ∈ tsupport test, point 0 = 0 →
      partialDerivativeWithin (range (𝓡∂ 3)) 0 function point = 0)
    (hequation : ∀ point ∈ tsupport test, 0 < point 0 →
      -coordinateLaplacian metric function point = source point) :
    IntegrableOn (fun point =>
      (∑ index, partialDerivative index test point *
        laplacianFluxVectorWithin metric (range (𝓡∂ 3)) function point index) -
        test point * (Real.sqrt (metric point).det * source point))
      {point : SpatialPoint | 0 < point 0} volume ∧
      (∫ point in {point : SpatialPoint | 0 < point 0},
        (∑ index, partialDerivative index test point *
          laplacianFluxVectorWithin metric (range (𝓡∂ 3)) function point index) -
          test point * (Real.sqrt (metric point).det * source point)) = 0 := by
  apply HalfSpaceClassicalWeakForm.spatial_test_defect_eq_zero 0
    (laplacianFluxVectorWithin metric (range (𝓡∂ 3)) function)
    (fun point => Real.sqrt (metric point).det * source point) test htest hsupport
  · intro point hpoint hnonnegative
    have hregion : point ∈ range (𝓡∂ 3) := by
      rwa [range_modelWithCornersEuclideanHalfSpace]
    simpa only [range_modelWithCornersEuclideanHalfSpace] using
      laplacianFluxVectorWithin_contDiffWithinAt_one
        (hmetric point hpoint hnonnegative) (hfunction point hpoint hnonnegative)
        (𝓡∂ 3).uniqueDiffOn hregion (hdet point hpoint hnonnegative)
  · intro point hpoint hzero
    simp only [laplacianFluxVectorWithin]
    apply Finset.sum_eq_zero
    intro index _
    by_cases hindex : index = 0
    · subst index
      rw [hnormal point hpoint hzero, mul_zero]
    · simp only [weightedInverseMetric, Matrix.smul_apply, smul_eq_mul,
        hmixed point hpoint hzero index hindex, mul_zero, zero_mul]
  · intro point hpoint hpositive
    have hregion := modelHalfSpace_mem_nhds_of_positive hpositive
    have hopen : IsOpen {other : SpatialPoint | 0 < other 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous
    have hflux : laplacianFluxVectorWithin metric (range (𝓡∂ 3)) function =ᶠ[𝓝 point]
        laplacianFluxVector metric function := by
      filter_upwards [hopen.mem_nhds hpositive] with other hother
      exact laplacianFluxVectorWithin_eq (modelHalfSpace_mem_nhds_of_positive hother)
    have hdivergence :
        spatialDivergence (laplacianFluxVectorWithin metric (range (𝓡∂ 3)) function) point =
          spatialDivergence (laplacianFluxVector metric function) point := by
      unfold spatialDivergence
      rw [hflux.fderiv_eq]
    rw [hdivergence, spatialDivergence_laplacianFlux_two
      ((hmetric point hpoint hpositive.le).contDiffAt hregion)
      ((hfunction point hpoint hpositive.le).contDiffAt hregion)
      (hdet point hpoint hpositive.le) hsymmetric]
    rw [← hequation point hpoint hpositive]
    ring

/-- The index order agrees with the principal matrix in the weak elliptic operator. -/
theorem integral_halfSpace_coordinate_equation_residual
    (metric : TensorField) (function source test : SpatialPoint → ℝ)
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (hmetric : ∀ point ∈ tsupport test, 0 ≤ point 0 →
      ContDiffWithinAt ℝ ∞ metric (range (𝓡∂ 3)) point)
    (hfunction : ∀ point ∈ tsupport test, 0 ≤ point 0 →
      ContDiffWithinAt ℝ 2 function (range (𝓡∂ 3)) point)
    (hdet : ∀ point ∈ tsupport test, 0 ≤ point 0 → 0 < (metric point).det)
    (hsymmetric : ∀ point row column, metric point row column = metric point column row)
    (hmixed : ∀ point ∈ tsupport test, point 0 = 0 → ∀ index, index ≠ 0 →
      (metric point)⁻¹ 0 index = 0)
    (hnormal : ∀ point ∈ tsupport test, point 0 = 0 →
      partialDerivativeWithin (range (𝓡∂ 3)) 0 function point = 0)
    (hequation : ∀ point ∈ tsupport test, 0 < point 0 →
      -coordinateLaplacian metric function point = source point) :
    IntegrableOn (fun point =>
      (∑ column, (∑ row, weightedInverseMetric metric point column row *
        partialDerivative row function point) * partialDerivative column test point) -
        (Real.sqrt (metric point).det * source point) * test point)
      {point : SpatialPoint | 0 < point 0} volume ∧
      (∫ point in {point : SpatialPoint | 0 < point 0},
        (∑ column, (∑ row, weightedInverseMetric metric point column row *
          partialDerivative row function point) * partialDerivative column test point) -
          (Real.sqrt (metric point).det * source point) * test point) = 0 := by
  obtain ⟨hintegrable, hintegral⟩ := integral_halfSpace_coordinate_equation_test
    metric function source test htest hsupport hmetric hfunction hdet hsymmetric hmixed hnormal hequation
  have hequal (point : SpatialPoint) (hpoint : point ∈ {point : SpatialPoint | 0 < point 0}) :
      (∑ index, partialDerivative index test point *
        laplacianFluxVectorWithin metric (range (𝓡∂ 3)) function point index) -
        test point * (Real.sqrt (metric point).det * source point) =
      (∑ column, (∑ row, weightedInverseMetric metric point column row *
        partialDerivative row function point) * partialDerivative column test point) -
        (Real.sqrt (metric point).det * source point) * test point := by
    rw [laplacianFluxVectorWithin_eq (modelHalfSpace_mem_nhds_of_positive hpoint)]
    have hsum : (∑ index, partialDerivative index test point *
        laplacianFluxVector metric function point index) =
        ∑ index, laplacianFluxVector metric function point index *
          partialDerivative index test point := by
      apply Finset.sum_congr rfl
      intro index _
      exact mul_comm _ _
    rw [hsum]
    simp only [laplacianFluxVector]
    ring
  have hmeasurable : MeasurableSet {point : SpatialPoint | 0 < point 0} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).measurableSet
  exact ⟨hintegrable.congr_fun hequal hmeasurable,
    (setIntegral_congr_fun hmeasurable hequal).symm.trans hintegral⟩

namespace BoundaryShear

theorem shearDerivative_injective_of_chart
    (coefficient : SpatialPoint → SpatialPoint)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = shearMap 0 coefficient)
    (hforward : ContDiffOn ℝ ∞ change change.source)
    (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    {point : SpatialPoint} (hpoint : point ∈ change.source)
    (hcoefficient : DifferentiableAt ℝ coefficient point) :
    Function.Injective (shearDerivative 0 coefficient point) := by
  have hchart : change.MDifferentiable 𝓘(ℝ, SpatialPoint) 𝓘(ℝ, SpatialPoint) :=
    ⟨hforward.contMDiffOn.mdifferentiableOn (by simp),
      hinverse.contMDiffOn.mdifferentiableOn (by simp)⟩
  have hderivative : fderiv ℝ change point = shearDerivative 0 coefficient point := by
    rw [hformula]
    exact (shearMap_hasFDerivAt 0 hcoefficient).fderiv
  have hmanifold : mfderiv 𝓘(ℝ, SpatialPoint) 𝓘(ℝ, SpatialPoint) change point =
      shearDerivative 0 coefficient point := by
    rw [mfderiv_eq_fderiv, hderivative]
    ext vector
    rfl
  have hinjective := hchart.mfderiv_injective hpoint
  rw [hmanifold] at hinjective
  exact hinjective

end BoundaryShear

namespace BoundaryPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem orthogonalizingCoefficient_contDiffOn_projectionTarget
    (center : BoundaryPoint M) (data : SmoothInitialData M) :
    ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹))
      (NeumannReflection.normalProjection 0 ⁻¹' (extChartAt (𝓡∂ 3) center.val).target) := by
  apply BoundaryShear.boundaryCoefficient_contDiffOn 0
  · intro point hpoint
    simpa only [range_modelWithCornersEuclideanHalfSpace] using
      extChartAt_target_mem_nhdsWithin_of_mem hpoint
  · exact inverseMetricInBoundaryCoordinates_entry_contDiffOn center data
  · intro point hpoint
    exact (metricInBoundaryCoordinates_posDef center data hpoint).inv.diag_pos

theorem exists_regular_boundary_shear_chart
    (center : BoundaryPoint M) (data : SmoothInitialData M) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    let coordinate := (extChartAt (𝓡∂ 3) center.val) center.val
    ∃ chart : OpenPartialHomeomorph SpatialPoint SpatialPoint,
      coordinate ∈ chart.source ∧ coordinate ∈ chart.target ∧
      (chart : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0 coefficient ∧
      ContDiffOn ℝ ∞ chart chart.source ∧ ContDiffOn ℝ ∞ chart.symm chart.target ∧
      ContDiffOn ℝ ∞ coefficient chart.source ∧
      MapsTo chart (chart.source ∩ range (𝓡∂ 3))
        (extChartAt (𝓡∂ 3) center.val).target := by
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let coordinate := (extChartAt (𝓡∂ 3) center.val) center.val
  obtain ⟨original, hsource, htarget, hformula, hforward, hinverse, hnormal, hinverseNormal, hmaps⟩ :=
    exists_boundary_shear_chart_in_target center data
  let domain := NeumannReflection.normalProjection 0 ⁻¹' (extChartAt (𝓡∂ 3) center.val).target
  have hopen : IsOpen domain := by
    apply BoundaryShear.normalProjection_preimage_open 0
    intro point hpoint
    simpa only [range_modelWithCornersEuclideanHalfSpace] using
      extChartAt_target_mem_nhdsWithin_of_mem hpoint
  have hzero : coordinate 0 = 0 :=
    height_on_boundary center center (_root_.mem_chart_source (EuclideanHalfSpace 3) center.val)
  have hdomain : coordinate ∈ domain := by
    change NeumannReflection.normalProjection 0 coordinate ∈ (extChartAt (𝓡∂ 3) center.val).target
    rw [BoundaryShear.normalProjection_fix 0 hzero]
    exact (extChartAt (𝓡∂ 3) center.val).map_source (mem_extChartAt_source center.val)
  let chart := original.restrOpen domain hopen
  have hchartSource : coordinate ∈ chart.source := ⟨hsource, hdomain⟩
  have hchartTarget : coordinate ∈ chart.target := by
    have h := chart.map_source hchartSource
    change original coordinate ∈ chart.target at h
    rwa [hformula, BoundaryShear.shearMap_fix_interface 0 coefficient coordinate hzero] at h
  refine ⟨chart, hchartSource, hchartTarget, hformula, hforward.mono inter_subset_left,
    hinverse.mono (fun _ hpoint => hpoint.1), ?_, ?_⟩
  · exact (orthogonalizingCoefficient_contDiffOn_projectionTarget center data).mono inter_subset_right
  · intro point hpoint
    exact hmaps ⟨hpoint.1.1, hpoint.2⟩

theorem integral_sheared_scalar_equation_test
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
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))
    (hneumann : ∀ point : BoundaryPoint M,
      point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source →
      (extChartAt (𝓡∂ 3) center.val) point.val ∈ tsupport test →
        mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = 0) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
    let scalar := function ∘ shearParametrization center coefficient
    let rhs := source ∘ shearParametrization center coefficient
    IntegrableOn (fun point =>
      (∑ column, (∑ row, weightedInverseMetric metric point column row *
        partialDerivative row scalar point) * partialDerivative column test point) -
        (Real.sqrt (metric point).det * rhs point) * test point)
      {point : SpatialPoint | 0 < point 0} volume ∧
      (∫ point in {point : SpatialPoint | 0 < point 0},
        (∑ column, (∑ row, weightedInverseMetric metric point column row *
          partialDerivative row scalar point) * partialDerivative column test point) -
          (Real.sqrt (metric point).det * rhs point) * test point) = 0 := by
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
  have hmixed (point : SpatialPoint) (hpoint : point ∈ tsupport test) (hzero : point 0 = 0)
      (index : SpatialIndex) (hindex : index ≠ 0) : (metric point)⁻¹ 0 index = 0 := by
    have htargetPoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
      have h := htarget point hpoint hzero.ge
      rwa [BoundaryShear.shearMap_fix_interface 0 coefficient point hzero] at h
    exact (BoundaryShear.actual_pulledBackMetric_inverse_mixed_zero 0
      (metricInBoundaryCoordinates center data) hzero
      (metricInBoundaryCoordinates_posDef center data htargetPoint)).2 index hindex
  have hnormal (coordinate : SpatialPoint) (hpoint : coordinate ∈ tsupport test)
      (hzero : coordinate 0 = 0) :
      partialDerivativeWithin (range (𝓡∂ 3)) 0 scalar coordinate = 0 := by
    have htargetPoint : coordinate ∈ (extChartAt (𝓡∂ 3) center.val).target := by
      have h := htarget coordinate hpoint hzero.ge
      rwa [BoundaryShear.shearMap_fix_interface 0 coefficient coordinate hzero] at h
    let point : BoundaryPoint M :=
      ⟨(extChartAt (𝓡∂ 3) center.val).symm coordinate,
        inverse_coordinate_mem_boundary center htargetPoint hzero⟩
    have hpointSource : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source := by
      simpa only [extChartAt_source] using
        (extChartAt (𝓡∂ 3) center.val).map_target htargetPoint
    have hchartPoint : (extChartAt (𝓡∂ 3) center.val) point.val = coordinate :=
      (extChartAt (𝓡∂ 3) center.val).right_inv htargetPoint
    have hfunctionAt : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point.val := by
      have h := (hfunction coordinate hpoint hzero.ge).mdifferentiableAt (by norm_num)
      change MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function
        ((extChartAt (𝓡∂ 3) center.val).symm
          (BoundaryShear.shearMap 0 coefficient coordinate)) at h
      rw [BoundaryShear.shearMap_fix_interface 0 coefficient coordinate hzero] at h
      exact h
    have h := shearedScalar_normalDerivative_eq_zero_of_neumann center data function point
      hpointSource hfunctionAt (hneumann point hpointSource (hchartPoint.symm ▸ hpoint))
    change fderivWithin ℝ scalar (range (𝓡∂ 3))
      ((extChartAt (𝓡∂ 3) center.val) point.val) (spatialDirection 0) = 0 at h
    rwa [hchartPoint] at h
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
  exact integral_halfSpace_coordinate_equation_residual metric scalar rhs test htest hsupport
    hmetric hscalar hdet hsymmetric hmixed hnormal hcoordinateEquation

end BoundaryPoint

end JSPPenrose
