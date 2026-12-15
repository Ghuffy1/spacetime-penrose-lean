module

public import JSPPenrose.ManifoldSurfaceArea
public import JSPPenrose.BoundarySurfaceDensity

/-!
The physical boundary chart has the exact tangential metric area density.
Its coordinate parametrization is the original smooth boundary inclusion,
and its differential is the tangential restriction of the inverse chart.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryPoint

noncomputable section

open Bundle Filter Function Manifold Matrix MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

def boundaryParametrization (center : BoundaryPoint M) (coordinate : SurfacePoint) : M :=
  ((chart center).symm coordinate).val

theorem boundaryParametrization_eq_chartInversePoint (center : BoundaryPoint M)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chart center).target) :
    boundaryParametrization center coordinate = chartInversePoint center coordinate :=
  chart_symm_apply center hcoordinate

theorem boundaryParametrization_smooth (center : BoundaryPoint M) :
    ContMDiffOn 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) ∞ (boundaryParametrization center) (chart center).target := by
  have hchart : chartAt SurfacePoint center = chart center := rfl
  have hinverse : ContMDiffOn 𝓘(ℝ, SurfacePoint) (𝓡 2) ∞
      (chart center).symm (chart center).target := by
    simpa only [hchart] using (contMDiffOn_chart_symm (I := 𝓡 2) (x := center) (n := ∞))
  exact inclusion_isSmoothEmbedding.contMDiff.comp_contMDiffOn hinverse

theorem boundaryParametrization_isEmbedding (center : BoundaryPoint M) :
    Topology.IsEmbedding (fun point : (chart center).target =>
      boundaryParametrization center point.val) :=
  Topology.IsEmbedding.subtypeVal.comp (chart center).symm.isEmbedding_restrict

theorem boundaryParametrization_mem_source (center : BoundaryPoint M)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chart center).target) :
    boundaryParametrization center coordinate ∈ (extChartAt (𝓡∂ 3) center.val).source := by
  simpa only [boundaryParametrization, extChartAt_source, chart_source, mem_preimage] using
    (chart center).map_target hcoordinate

theorem boundaryParametrization_coordinate (center : BoundaryPoint M)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chart center).target) :
    (extChartAt (𝓡∂ 3) center.val) (boundaryParametrization center coordinate) =
      BoundaryModel.inclusion coordinate := by
  rw [boundaryParametrization, chart_symm_apply center hcoordinate]
  change (𝓡∂ 3) ((chartAt (EuclideanHalfSpace 3) center.val)
    ((chartAt (EuclideanHalfSpace 3) center.val).symm (BoundaryModel.halfSpaceInclusion coordinate))) = _
  rw [(chartAt (EuclideanHalfSpace 3) center.val).right_inv hcoordinate]
  rfl

theorem boundaryParametrization_differential (center : BoundaryPoint M)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chart center).target) :
    mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) (boundaryParametrization center) coordinate =
      tangentialInverseDifferential center (BoundaryModel.inclusion coordinate) := by
  have hsource := boundaryParametrization_mem_source center hcoordinate
  have hsmoothAt := (boundaryParametrization_smooth center coordinate hcoordinate).contMDiffAt
    ((chart center).open_target.mem_nhds hcoordinate)
  have hchartAt : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint)
      (extChartAt (𝓡∂ 3) center.val) (boundaryParametrization center coordinate) :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hsource)
  have hequal : (extChartAt (𝓡∂ 3) center.val ∘ boundaryParametrization center) =ᶠ[𝓝 coordinate]
      BoundaryModel.inclusion := by
    filter_upwards [(chart center).open_target.mem_nhds hcoordinate] with other hother
    exact boundaryParametrization_coordinate center hother
  have hderivative := hequal.mfderiv_eq (I := 𝓘(ℝ, SurfacePoint)) (I' := 𝓘(ℝ, SpatialPoint))
  rw [mfderiv_comp coordinate hchartAt (hsmoothAt.mdifferentiableAt (by simp)),
    BoundaryModel.inclusion.mfderiv_eq] at hderivative
  have hcancel := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡∂ 3) hsource
  rw [boundaryParametrization_coordinate center hcoordinate] at hcancel
  ext vector
  have hvector := congrArg
    (fun derivative : SurfacePoint →L[ℝ] SpatialPoint =>
      inverseDifferentialWithin center (BoundaryModel.inclusion coordinate) (derivative vector))
    hderivative
  have hcancelVector := congrArg
    (fun derivative : SpatialPoint →L[ℝ] SpatialPoint => derivative
      (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) (boundaryParametrization center) coordinate vector)) hcancel
  change inverseDifferentialWithin center (BoundaryModel.inclusion coordinate)
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) (extChartAt (𝓡∂ 3) center.val)
        (boundaryParametrization center coordinate)
        (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) (boundaryParametrization center) coordinate vector)) =
      inverseDifferentialWithin center (BoundaryModel.inclusion coordinate)
        (BoundaryModel.inclusion vector) at hvector
  change inverseDifferentialWithin center (BoundaryModel.inclusion coordinate)
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) (extChartAt (𝓡∂ 3) center.val)
        (boundaryParametrization center coordinate)
        (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) (boundaryParametrization center) coordinate vector)) =
      mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) (boundaryParametrization center) coordinate vector at hcancelVector
  exact hcancelVector.symm.trans hvector

theorem boundaryParametrization_differential_injective (center : BoundaryPoint M)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chart center).target) :
    Injective (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) (boundaryParametrization center) coordinate) := by
  rw [boundaryParametrization_differential center hcoordinate]
  have htarget : BoundaryModel.inclusion coordinate ∈ (extChartAt (𝓡∂ 3) center.val).target := by
    rw [← boundaryParametrization_coordinate center hcoordinate]
    exact (extChartAt (𝓡∂ 3) center.val).map_source
      (boundaryParametrization_mem_source center hcoordinate)
  have hinclusion : Injective (BoundaryModel.inclusion : SurfacePoint → SpatialPoint) := by
    intro first second hequal
    exact (BoundaryModel.projection_inclusion first).symm.trans
      ((congrArg BoundaryModel.projection hequal).trans (BoundaryModel.projection_inclusion second))
  exact (isInvertible_mfderivWithin_extChartAt_symm htarget).injective.comp hinclusion

theorem boundaryParametrization_areaDensity (center : BoundaryPoint M) (data : SmoothInitialData M)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chart center).target) :
    data.parametricAreaDensity (boundaryParametrization center) coordinate =
      Real.sqrt (tangentialMetric
        (metricInBoundaryCoordinates center data (BoundaryModel.inclusion coordinate))).det := by
  have hinverse : (extChartAt (𝓡∂ 3) center.val).symm (BoundaryModel.inclusion coordinate) =
      boundaryParametrization center coordinate := by
    rw [← boundaryParametrization_coordinate center hcoordinate]
    exact (extChartAt (𝓡∂ 3) center.val).left_inv
      (boundaryParametrization_mem_source center hcoordinate)
  have hgram : data.parametricMetricGram (boundaryParametrization center) coordinate =
      tangentialMetric (metricInBoundaryCoordinates center data (BoundaryModel.inclusion coordinate)) := by
    ext first second
    change data.metric.inner (boundaryParametrization center coordinate)
        (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) (boundaryParametrization center) coordinate
          (EuclideanSpace.basisFun (Fin 2) ℝ first))
        (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) (boundaryParametrization center) coordinate
          (EuclideanSpace.basisFun (Fin 2) ℝ second)) =
      data.metric.inner ((extChartAt (𝓡∂ 3) center.val).symm (BoundaryModel.inclusion coordinate))
        (inverseDifferentialWithin center (BoundaryModel.inclusion coordinate) (spatialDirection first.succ))
        (inverseDifferentialWithin center (BoundaryModel.inclusion coordinate) (spatialDirection second.succ))
    rw [boundaryParametrization_differential center hcoordinate]
    change data.metric.inner (boundaryParametrization center coordinate)
        (inverseDifferentialWithin center (BoundaryModel.inclusion coordinate)
          (BoundaryModel.inclusion (EuclideanSpace.basisFun (Fin 2) ℝ first)))
        (inverseDifferentialWithin center (BoundaryModel.inclusion coordinate)
          (BoundaryModel.inclusion (EuclideanSpace.basisFun (Fin 2) ℝ second))) =
      data.metric.inner ((extChartAt (𝓡∂ 3) center.val).symm (BoundaryModel.inclusion coordinate))
        (inverseDifferentialWithin center (BoundaryModel.inclusion coordinate) (spatialDirection first.succ))
        (inverseDifferentialWithin center (BoundaryModel.inclusion coordinate) (spatialDirection second.succ))
    rw [BoundaryModel.inclusion_basis, BoundaryModel.inclusion_basis, hinverse]
  exact congrArg (fun matrix : Matrix (Fin 2) (Fin 2) ℝ => Real.sqrt matrix.det) hgram

theorem area_boundaryChart_image (center : BoundaryPoint M) (data : SmoothInitialData M)
    {subset : Set SurfacePoint} (hsubset : MeasurableSet subset)
    (htarget : subset ⊆ (chart center).target) :
    data.surfaceAreaMeasure (boundaryParametrization center '' subset) =
      ∫⁻ coordinate in subset, ENNReal.ofReal (Real.sqrt (tangentialMetric
        (metricInBoundaryCoordinates center data (BoundaryModel.inclusion coordinate))).det) := by
  have harea := data.parametric_surface_area_of_embedding (boundaryParametrization center)
    (chart center).target (chart center).open_target
    ((boundaryParametrization_smooth center).of_le (by simp))
    (fun _ hpoint => boundaryParametrization_differential_injective center hpoint)
    (boundaryParametrization_isEmbedding center) hsubset htarget
  rw [harea]
  apply setLIntegral_congr_fun hsubset
  intro coordinate hcoordinate
  change ENNReal.ofReal (data.parametricAreaDensity (boundaryParametrization center) coordinate) =
    ENNReal.ofReal (Real.sqrt (tangentialMetric
      (metricInBoundaryCoordinates center data (BoundaryModel.inclusion coordinate))).det)
  rw [boundaryParametrization_areaDensity center data (htarget hcoordinate)]

end

end JSPPenrose.BoundaryPoint
