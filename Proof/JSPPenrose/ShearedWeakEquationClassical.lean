module

public import JSPPenrose.InteriorC1ToC2
public import JSPPenrose.CofinalScalarWeakSolution

/-!
One-sided C2 regularity identifies the actual sheared weak equation with
the intrinsic scalar PDE. Tests supported in the open upper half-ball
have zero boundary trace. The coordinate regularity also gives intrinsic
C2 regularity at points of the flat face.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

/-- Continuity on the test region suffices for the residual-to-weak bridge. -/
theorem localWeakSol_of_continuous_residual
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (coefficient : TensorField) (hcoefficient : ContinuousOn coefficient region)
    (function source : SpatialPoint → ℝ)
    (hfunction : ContDiffOn ℝ 2 function region) (hsource : ContinuousOn source region)
    (hresidual : ∀ test : SpatialPoint → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test → tsupport test ⊆ region →
        (∫ point, coordinateWeakResidual coefficient
          (fun direction => partialD direction function) source test point) = 0) :
    LocalWeakSol region coefficient (fun _ _ => 0) (fun _ => 0)
      source function (fun direction => partialD direction function) := by
  intro test htest hsupport hsubset
  have hpartial (direction : SpatialIndex) : ContinuousOn (partialD direction function) region :=
    (hfunction.continuousOn_fderiv_of_isOpen hregion (by norm_num)).clm_apply continuousOn_const
  have htestPartial (direction : SpatialIndex) : Continuous (partialD direction test) :=
    (htest.continuous_fderiv (by simp)).clm_apply continuous_const
  have htestPartialZero (point : SpatialPoint) (hpoint : point ∉ tsupport test)
      (direction : SpatialIndex) : partialD direction test point = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h => hpoint (tsupport_partialD_subset direction test h))
  have hterm (row column : SpatialIndex) : Integrable (fun point =>
      coefficient point row column * partialD row function point * partialD column test point) :=
    integrable_of_tsupport_subset_compact _ (tsupport test) hsupport
      (((((tensorEntryMap row column).continuous.comp_continuousOn hcoefficient).mul
        (hpartial row)).mono hsubset).mul (htestPartial column).continuousOn)
      (fun point hpoint => by
        by_contra houtside
        apply hpoint
        change coefficient point row column * partialD row function point * partialD column test point = 0
        rw [htestPartialZero point houtside column, mul_zero])
  have hsourceTerm : Integrable (fun point => source point * test point) :=
    integrable_of_tsupport_subset_compact _ (tsupport test) hsupport
      ((hsource.mono hsubset).mul htest.continuous.continuousOn)
      (fun point hpoint => by
        by_contra houtside
        apply hpoint
        change source point * test point = 0
        rw [image_eq_zero_of_notMem_tsupport houtside, mul_zero])
  have hsum : Integrable (fun point => ∑ row, ∑ column,
      coefficient point row column * partialD row function point * partialD column test point) :=
    integrable_finsetSum _ fun row _ => integrable_finsetSum _ fun column _ => hterm row column
  have hresidualEq : coordinateWeakResidual coefficient (fun direction => partialD direction function)
      source test = fun point => (∑ row, ∑ column,
        coefficient point row column * partialD row function point * partialD column test point) -
          source point * test point := by
    funext point
    dsimp only [coordinateWeakResidual]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hzero := hresidual test htest hsupport hsubset
  rw [hresidualEq, integral_sub hsum hsourceTerm] at hzero
  have hintegral := sub_eq_zero.mp hzero
  have htermRegion (row column : SpatialIndex) :
      (∫ point in region, coefficient point row column *
        partialD row function point * partialD column test point) =
      ∫ point, coefficient point row column * partialD row function point * partialD column test point :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun point hpoint => by
      rw [htestPartialZero point (fun h => hpoint (hsubset h)) column, mul_zero]
  have hsourceRegion : (∫ point in region, source point * test point) =
      ∫ point, source point * test point :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun point hpoint => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsubset h)), mul_zero]
  simp only [zero_mul, integral_zero, Finset.sum_const_zero, add_zero]
  simp_rw [htermRegion]
  rw [hsourceRegion]
  calc
    (∑ row, ∑ column, ∫ point,
      coefficient point row column * partialD row function point * partialD column test point) =
        ∫ point, ∑ row, ∑ column,
          coefficient point row column * partialD row function point * partialD column test point := by
      symm
      rw [integral_finsetSum _ (fun row _ => integrable_finsetSum _ (fun column _ => hterm row column))]
      apply Finset.sum_congr rfl
      intro row _
      exact integral_finsetSum _ (fun column _ => hterm row column)
    _ = ∫ point, source point * test point := hintegral

theorem localWeakSol_on_upperHalfBall_of_boundary_residual
    (base : SpatialPoint) (radius : ℝ)
    (coefficient : TensorField)
    (hcoefficient : ContinuousOn coefficient (ball base radius ∩ NeumannReflection.upperHalfSpace 0))
    (function source : SpatialPoint → ℝ) (boundarySource : (Fin 2 → ℝ) → ℝ)
    (hfunction : ContDiffOn ℝ 2 function (ball base radius ∩ NeumannReflection.upperHalfSpace 0))
    (hsource : ContinuousOn source (ball base radius ∩ NeumannReflection.upperHalfSpace 0))
    (hresidual : ∀ test : SpatialPoint → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test → tsupport test ⊆ ball base radius →
        (∫ point in NeumannReflection.upperHalfSpace 0,
          coordinateWeakResidual coefficient (fun direction => partialD direction function) source test point) =
            ∫ coordinate : Fin 2 → ℝ,
              test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) * boundarySource coordinate) :
    LocalWeakSol (ball base radius ∩ NeumannReflection.upperHalfSpace 0)
      coefficient (fun _ _ => 0) (fun _ => 0) source function
      (fun direction => partialD direction function) := by
  have hopen : IsOpen (ball base radius ∩ NeumannReflection.upperHalfSpace (0 : SpatialIndex)) :=
    isOpen_ball.inter (isOpen_lt (f := fun _ : SpatialPoint => (0 : ℝ))
      (g := fun point : SpatialPoint => point (0 : SpatialIndex)) continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous)
  apply localWeakSol_of_continuous_residual _ hopen coefficient hcoefficient function source hfunction hsource
  intro test htest hsupport hsubset
  have hboundary (coordinate : Fin 2 → ℝ) :
      test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hsupportPoint
    have hpositive : 0 < (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) 0 :=
      (hsubset hsupportPoint).2
    simp only [HalfSpaceClassicalWeakForm.spatialBoundaryPoint_normal, lt_self_iff_false] at hpositive
  have hzero := hresidual test htest hsupport (hsubset.trans inter_subset_left)
  simp only [hboundary, zero_mul, integral_zero] at hzero
  have hrestriction :
      (∫ point in NeumannReflection.upperHalfSpace (0 : SpatialIndex),
        coordinateWeakResidual coefficient (fun direction => partialD direction function) source test point) =
      ∫ point, coordinateWeakResidual coefficient (fun direction => partialD direction function) source test point :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun point hpoint =>
      coordinateWeakResidual_eq_zero_off_support coefficient _ source test
        (fun h => hpoint (hsubset h).2)
  exact hrestriction.symm.trans hzero

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem ScalarAnalyticCoordinates.scalar_contMDiffAt_of_closedBall
    (coordinates : ScalarAnalyticCoordinates M) (function : M → ℝ)
    (base : SpatialPoint) (radius : ℝ)
    (hscalar : ContDiffOn ℝ 2 (function ∘ coordinates.parametrization)
      (closedBall base radius ∩ coordinates.modelDomain))
    {point : M} (hpoint : point ∈ coordinates.domain)
    (hcoordinate : coordinates.coordinate point ∈ ball base radius) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point := by
  let domain := coordinates.domain ∩ coordinates.coordinate ⁻¹' ball base radius
  have hopen : IsOpen domain :=
    coordinates.coordinate_smooth.continuousOn.isOpen_inter_preimage coordinates.domain_open isOpen_ball
  have hmaps : MapsTo coordinates.coordinate domain (closedBall base radius ∩ coordinates.modelDomain) :=
    fun other hother => ⟨ball_subset_closedBall hother.2,
      coordinates.target_subset_model (coordinates.coordinate_mapsTo hother.1)⟩
  have hcomposition : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2
      ((function ∘ coordinates.parametrization) ∘ coordinates.coordinate) domain :=
    hscalar.contMDiffOn.comp ((coordinates.coordinate_smooth.mono inter_subset_left).of_le (by simp)) hmaps
  have hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function domain := by
    apply hcomposition.congr
    intro other hother
    change function other = function (coordinates.parametrization (coordinates.coordinate other))
    rw [coordinates.parametrization_coordinate other hother.1]
  exact hfunction.contMDiffAt (hopen.mem_nhds ⟨hpoint, hcoordinate⟩)

namespace BoundaryScalarPatch

theorem parametrization_mem_domain_of_mem_ball
    {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    {point : SpatialPoint} (hpoint : point ∈ ball patch.base patch.radius)
    (hhalf : point ∈ range (𝓡∂ 3)) :
    patch.coordinates.parametrization point ∈ patch.coordinates.domain := by
  have hsource := patch.closedBall_subset_source
    (closedBall_subset_closedBall patch.radius_le_outerRadius (ball_subset_closedBall hpoint))
  have htarget := patch.maps_halfSpace ⟨hsource, hhalf⟩
  have hformula : (patch.change : SpatialPoint → SpatialPoint) =
      BoundaryShear.shearMap 0 patch.coefficient := patch.formula
  have hparametrization : patch.coordinates.parametrization point =
      (extChartAt (𝓡∂ 3) patch.center.val).symm (patch.change point) := by
    rw [hformula]
    rfl
  change patch.coordinates.parametrization point ∈ (extChartAt (𝓡∂ 3) patch.center.val).source ∧
    (extChartAt (𝓡∂ 3) patch.center.val) (patch.coordinates.parametrization point) ∈ patch.change.target ∧
      patch.change.symm ((extChartAt (𝓡∂ 3) patch.center.val)
        (patch.coordinates.parametrization point)) ∈ ball patch.base patch.radius
  rw [hparametrization]
  refine ⟨(extChartAt (𝓡∂ 3) patch.center.val).map_target htarget, ?_, ?_⟩
  · rw [(extChartAt (𝓡∂ 3) patch.center.val).right_inv htarget]
    exact patch.change.map_source hsource
  · rw [(extChartAt (𝓡∂ 3) patch.center.val).right_inv htarget, patch.change.left_inv hsource]
    exact hpoint

theorem classical_equation_of_C2_boundary_residual
    {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    (radius : ℝ) (hradius : radius ≤ patch.radius)
    (function drift regularizer forcing : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (hscalar : ContDiffOn ℝ 2 (function ∘ patch.coordinates.parametrization)
      (closedBall patch.base radius ∩ range (𝓡∂ 3)))
    (hresidual :
      let metric := BoundaryShear.pulledBackMetric 0 patch.coefficient
        (BoundaryPoint.metricInBoundaryCoordinates patch.center data)
      let source := fun point => Real.sqrt (metric point).det *
        data.regularizedLaplacianSource function drift regularizer forcing
          (patch.coordinates.parametrization point)
      ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
        tsupport test ⊆ ball patch.base radius →
        (∫ point in NeumannReflection.upperHalfSpace 0,
          coordinateWeakResidual (fun point row column => weightedInverseMetric metric point column row)
            (fun direction => partialD direction (function ∘ patch.coordinates.parametrization)) source test point) =
          ∫ coordinate : Fin 2 → ℝ,
            test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
              BoundaryPoint.coordinateBoundaryDensity patch.center data
                (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)) :
    (∀ point ∈ ball patch.base radius ∩ range (𝓡∂ 3),
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (patch.coordinates.parametrization point)) ∧
    ∀ point ∈ ball patch.base radius ∩ NeumannReflection.upperHalfSpace 0,
      -data.laplacian function (patch.coordinates.parametrization point) =
        data.regularizedLaplacianSource function drift regularizer forcing
          (patch.coordinates.parametrization point) := by
  let compact := closedBall patch.base radius ∩ range (𝓡∂ 3)
  let region := ball patch.base radius ∩ NeumannReflection.upperHalfSpace (0 : SpatialIndex)
  let chart := (interiorSmoothCoordinateChart patch.center.val).changeCoordinates
    patch.change patch.forward_smooth patch.inverse_smooth
  let scalar := function ∘ patch.coordinates.parametrization
  let metric := BoundaryShear.pulledBackMetric 0 patch.coefficient
    (BoundaryPoint.metricInBoundaryCoordinates patch.center data)
  let principal : TensorField := fun point row column => weightedInverseMetric metric point column row
  let source := fun point => Real.sqrt (metric point).det *
    data.regularizedLaplacianSource function drift regularizer forcing (patch.coordinates.parametrization point)
  have hhalf (point : SpatialPoint) (hpoint : point ∈ region) : point ∈ range (𝓡∂ 3) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (show 0 < point (0 : SpatialIndex) from hpoint.2).le
  have hball (point : SpatialPoint) (hpoint : point ∈ ball patch.base radius) :
      point ∈ ball patch.base patch.radius := ball_subset_ball hradius hpoint
  have htarget (point : SpatialPoint) (hpoint : point ∈ region) : point ∈ chart.chart.target := by
    have hsource := patch.closedBall_subset_source
      (closedBall_subset_closedBall patch.radius_le_outerRadius (ball_subset_closedBall (hball point hpoint.1)))
    refine ⟨hsource, ?_⟩
    have hsheartarget := patch.maps_halfSpace ⟨hsource, hhalf point hpoint⟩
    have hinterior : patch.change point ∈ interior (range (𝓡∂ 3)) := by
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      change 0 < patch.change point (0 : SpatialIndex)
      rw [patch.change_normal]
      exact hpoint.2
    exact BoundaryPoint.mem_interior_target patch.center hsheartarget hinterior
  have hinverse : (chart.chart.symm : SpatialPoint → M) = patch.coordinates.parametrization := by
    rw [SmoothCoordinateChart.changeCoordinates_inverse]
    change (extChartAt (𝓡∂ 3) patch.center.val).symm ∘ patch.change =
      BoundaryPoint.shearParametrization patch.center patch.coefficient
    rw [patch.formula]
    rfl
  have hmetric (point : SpatialPoint) (hpoint : point ∈ region) :
      chart.metricInCoordinates data point = metric point :=
    BoundaryPoint.shearedInterior_metric patch.center data patch.coefficient patch.change patch.formula
      patch.forward_smooth patch.inverse_smooth (htarget point hpoint)
      (((patch.coefficient_smooth point (htarget point hpoint).1).contDiffAt
        (patch.change.open_source.mem_nhds (htarget point hpoint).1)).differentiableAt (by simp))
  have hopen : IsOpen region := isOpen_ball.inter
    (isOpen_lt (f := fun _ : SpatialPoint => (0 : ℝ))
      (g := fun point : SpatialPoint => point (0 : SpatialIndex)) continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous)
  have hregionSubset : region ⊆ compact := fun point hpoint =>
    ⟨ball_subset_closedBall hpoint.1, hhalf point hpoint⟩
  have hscalarRegion : ContDiffOn ℝ 2 scalar region :=
    hscalar.mono hregionSubset
  have hprincipalContinuous : ContinuousOn principal region := by
    apply continuousOn_pi.2
    intro row
    apply continuousOn_pi.2
    intro column
    have hweighted : ContinuousOn (weightedInverseMetric (chart.metricInCoordinates data)) region :=
      fun point hpoint => (weightedInverseMetric_contDiffAt
        (chart.metricInCoordinates_contDiffAt data (htarget point hpoint))
        (chart.metricInCoordinates_posDef data (htarget point hpoint)).det_pos).continuousAt.continuousWithinAt
    have hentry := (tensorEntryMap column row).continuous.comp_continuousOn hweighted
    apply hentry.congr
    intro point hpoint
    change weightedInverseMetric metric point column row =
      weightedInverseMetric (chart.metricInCoordinates data) point column row
    simp only [weightedInverseMetric, hmetric point hpoint]
  have hsourceEq : EqOn source (chart.scaledCoordinateSource data function drift regularizer forcing 1) region := by
    intro point hpoint
    simp only [source, SmoothCoordinateChart.scaledCoordinateSource, one_mul,
      hinverse, hmetric point hpoint]
  have hsourceContinuous : ContinuousOn source region :=
    (chart.scaledCoordinateSource_continuousOn_of_C1 data function drift regularizer forcing 1
      hdrift hregularizer hforcing region hopen (fun point hpoint => htarget point hpoint) hfunction).congr
        (fun point hpoint => hsourceEq hpoint)
  have hweak := localWeakSol_on_upperHalfBall_of_boundary_residual patch.base radius principal
    hprincipalContinuous scalar source
    (fun coordinate => BoundaryPoint.coordinateBoundaryDensity patch.center data
      (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))
    hscalarRegion hsourceContinuous hresidual
  have hprincipalEq : EqOn principal (weightedInverseMetric (chart.metricInCoordinates data)) region := by
    intro point hpoint
    ext row column
    have hsymm : (chart.metricInCoordinates data point).IsSymm := by
      ext first second
      exact chart.metricInCoordinates_symmetric data point second first
    change weightedInverseMetric metric point column row =
      weightedInverseMetric (chart.metricInCoordinates data) point row column
    simp only [weightedInverseMetric, ← hmetric point hpoint, Matrix.smul_apply, smul_eq_mul]
    rw [hsymm.inv.apply row column]
  have hchartWeak := localWeakSol_congr_principal_source hopen.measurableSet principal
    (weightedInverseMetric (chart.metricInCoordinates data)) source
    (chart.scaledCoordinateSource data function drift regularizer forcing 1)
    scalar (fun direction => partialD direction scalar) hprincipalEq hsourceEq hweak
  have hchartScalar : ContDiffOn ℝ 2 (function ∘ chart.chart.symm) region := by
    rwa [hinverse]
  have hclassical := chart.regularized_equation_of_C2_localWeakSol data region hopen
    (fun point hpoint => htarget point hpoint) function drift regularizer forcing
    hfunction hdrift hregularizer hforcing hchartScalar (by simpa only [hinverse] using hchartWeak)
  constructor
  · intro point hpoint
    have hpointTarget : point ∈ patch.coordinates.target :=
      ⟨ball_subset_closedBall (hball point hpoint.1), hpoint.2⟩
    apply patch.coordinates.scalar_contMDiffAt_of_closedBall function patch.base radius hscalar
      (patch.parametrization_mem_domain_of_mem_ball (hball point hpoint.1) hpoint.2)
    simpa only [patch.coordinates.coordinate_parametrization point hpointTarget] using hpoint.1
  · intro point hpoint
    simpa only [hinverse] using (hclassical point hpoint).2

end BoundaryScalarPatch

end

end JSPPenrose
