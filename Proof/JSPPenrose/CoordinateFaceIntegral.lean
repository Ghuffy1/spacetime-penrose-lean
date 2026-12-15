module

public import JSPPenrose.BoundaryChartIntegral

/-!
The zero-coordinate face of a smooth Euclidean chart carries the
Hausdorff surface measure with its actual tangential metric density.
The integral formula is compatible with the flat face used by Green's
formula on the positive coordinate half-space.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Filter Function Manifold MeasureTheory Set WithLp
open scoped Topology ContDiff Manifold ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

def faceDomain (chart : SmoothCoordinateChart M) : Set SurfacePoint :=
  BoundaryModel.inclusion ⁻¹' chart.chart.target

def faceParametrization (chart : SmoothCoordinateChart M) (coordinate : SurfacePoint) : M :=
  chart.chart.symm (BoundaryModel.inclusion coordinate)

theorem isOpen_faceDomain (chart : SmoothCoordinateChart M) : IsOpen chart.faceDomain :=
  chart.chart.open_target.preimage BoundaryModel.inclusion.continuous

theorem faceParametrization_smooth (chart : SmoothCoordinateChart M) :
    ContMDiffOn 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) ∞ chart.faceParametrization chart.faceDomain :=
  chart.inverse_smooth.comp BoundaryModel.inclusion.contMDiffOn (fun _ hpoint => hpoint)

theorem faceParametrization_differential (chart : SmoothCoordinateChart M)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ chart.faceDomain) :
    mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) chart.faceParametrization coordinate =
      (chart.inverseDifferential (BoundaryModel.inclusion coordinate)).comp BoundaryModel.inclusion := by
  have hinverse := (chart.inverse_smooth _ hcoordinate).contMDiffAt
    (chart.chart.open_target.mem_nhds hcoordinate)
  change mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3)
      (chart.chart.symm ∘ BoundaryModel.inclusion) coordinate = _
  have hchain := mfderiv_comp coordinate (hinverse.mdifferentiableAt (by simp))
    BoundaryModel.inclusion.mdifferentiableAt
  simpa only [ContinuousLinearMap.mfderiv_eq, inverseDifferential] using hchain

theorem faceParametrization_differential_injective (chart : SmoothCoordinateChart M)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ chart.faceDomain) :
    Injective (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) chart.faceParametrization coordinate) := by
  rw [chart.faceParametrization_differential hcoordinate]
  apply (chart.inverseDifferential_injective hcoordinate).comp
  change Injective (BoundaryModel.inclusion : SurfacePoint → SpatialPoint)
  exact (show LeftInverse BoundaryModel.projection BoundaryModel.inclusion from
    BoundaryModel.projection_inclusion).injective

theorem faceParametrization_isEmbedding (chart : SmoothCoordinateChart M) :
    Topology.IsEmbedding (fun point : chart.faceDomain => chart.faceParametrization point.val) := by
  have hinclusion : Topology.IsEmbedding BoundaryModel.inclusion :=
    (show LeftInverse BoundaryModel.projection BoundaryModel.inclusion from
      BoundaryModel.projection_inclusion).isEmbedding
      BoundaryModel.projection.continuous BoundaryModel.inclusion.continuous
  have hrestricted : Topology.IsEmbedding (fun point : chart.faceDomain =>
      BoundaryModel.inclusion point.val) := hinclusion.comp Topology.IsEmbedding.subtypeVal
  exact chart.chart.symm.isEmbedding_restrict.comp
    (hrestricted.codRestrict chart.chart.target (fun point => point.property))

theorem faceParametrization_measurableEmbedding (chart : SmoothCoordinateChart M) :
    MeasurableEmbedding (fun point : chart.faceDomain => chart.faceParametrization point.val) := by
  letI : LocallyCompactSpace chart.faceDomain := chart.isOpen_faceDomain.locallyCompactSpace
  have hcontinuous : Continuous (fun point : chart.faceDomain => chart.faceParametrization point.val) :=
    continuousOn_iff_continuous_restrict.mp chart.faceParametrization_smooth.continuousOn
  obtain ⟨compactSets, hcompactSets, hcover⟩ := isSigmaCompact_range hcontinuous
  have hrange : MeasurableSet (range (fun point : chart.faceDomain =>
      chart.faceParametrization point.val)) := by
    rw [← hcover]
    exact MeasurableSet.iUnion (fun index => (hcompactSets index).isClosed.measurableSet)
  exact chart.faceParametrization_isEmbedding.measurableEmbedding hrange

theorem faceParametrization_image (chart : SmoothCoordinateChart M) :
    chart.faceParametrization '' chart.faceDomain =
      chart.chart.source ∩ {point : M | chart.chart point 0 = 0} := by
  ext point
  constructor
  · rintro ⟨coordinate, hcoordinate, rfl⟩
    refine ⟨chart.chart.map_target hcoordinate, ?_⟩
    change chart.chart (chart.chart.symm (BoundaryModel.inclusion coordinate)) 0 = 0
    rw [chart.chart.right_inv hcoordinate, BoundaryModel.inclusion_zero]
  · rintro ⟨hsource, hzero⟩
    have hflat := BoundaryModel.inclusion_projection hzero
    have hcoordinate : BoundaryModel.projection (chart.chart point) ∈ chart.faceDomain := by
      change BoundaryModel.inclusion (BoundaryModel.projection (chart.chart point)) ∈ chart.chart.target
      rw [hflat]
      exact chart.chart.map_source hsource
    refine ⟨BoundaryModel.projection (chart.chart point), hcoordinate, ?_⟩
    change chart.chart.symm (BoundaryModel.inclusion (BoundaryModel.projection (chart.chart point))) = point
    rw [hflat, chart.chart.left_inv hsource]

theorem faceParametrization_areaDensity (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ chart.faceDomain) :
    data.parametricAreaDensity chart.faceParametrization coordinate =
      Real.sqrt (tangentialMetric (chart.metricInCoordinates data (BoundaryModel.inclusion coordinate))).det := by
  have hgram : data.parametricMetricGram chart.faceParametrization coordinate =
      tangentialMetric (chart.metricInCoordinates data (BoundaryModel.inclusion coordinate)) := by
    ext first second
    have hdifferential (index : Fin 2) :
        mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) chart.faceParametrization coordinate
          (EuclideanSpace.basisFun (Fin 2) ℝ index) =
        chart.inverseDifferential (BoundaryModel.inclusion coordinate) (spatialDirection index.succ) := by
      have h := congrArg
        (fun derivative : SurfacePoint →L[ℝ] SpatialTangent (chart.faceParametrization coordinate) =>
          derivative (EuclideanSpace.basisFun (Fin 2) ℝ index))
        (chart.faceParametrization_differential hcoordinate)
      change mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) chart.faceParametrization coordinate
          (EuclideanSpace.basisFun (Fin 2) ℝ index) =
        chart.inverseDifferential (BoundaryModel.inclusion coordinate)
          (BoundaryModel.inclusion (EuclideanSpace.basisFun (Fin 2) ℝ index)) at h
      rw [BoundaryModel.inclusion_basis] at h
      exact h
    change data.metric.inner (chart.faceParametrization coordinate)
      (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) chart.faceParametrization coordinate
        (EuclideanSpace.basisFun (Fin 2) ℝ first))
      (mfderiv 𝓘(ℝ, SurfacePoint) (𝓡∂ 3) chart.faceParametrization coordinate
        (EuclideanSpace.basisFun (Fin 2) ℝ second)) = _
    rw [hdifferential first, hdifferential second]
    rfl
  exact congrArg (fun matrix : Matrix (Fin 2) (Fin 2) ℝ => Real.sqrt matrix.det) hgram

theorem area_faceParametrization_image (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {subset : Set SurfacePoint} (hsubset : MeasurableSet subset)
    (hdomain : subset ⊆ chart.faceDomain) :
    data.surfaceAreaMeasure (chart.faceParametrization '' subset) =
      ∫⁻ coordinate in subset, ENNReal.ofReal (Real.sqrt
        (tangentialMetric (chart.metricInCoordinates data (BoundaryModel.inclusion coordinate))).det) := by
  rw [data.parametric_surface_area_of_embedding chart.faceParametrization chart.faceDomain
    chart.isOpen_faceDomain (chart.faceParametrization_smooth.of_le (by simp))
    (fun _ hpoint => chart.faceParametrization_differential_injective hpoint)
    chart.faceParametrization_isEmbedding hsubset hdomain]
  exact setLIntegral_congr_fun hsubset (fun coordinate hcoordinate => by
    rw [chart.faceParametrization_areaDensity data (hdomain hcoordinate)])

theorem integrable_face_iff (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) :
    IntegrableOn function (chart.chart.source ∩ {point : M | chart.chart point 0 = 0})
      data.surfaceAreaMeasure ↔
    IntegrableOn (fun coordinate =>
      Real.sqrt (tangentialMetric (chart.metricInCoordinates data (BoundaryModel.inclusion coordinate))).det *
        function (chart.chart.symm (BoundaryModel.inclusion coordinate))) chart.faceDomain volume := by
  have h := data.integrable_parametricSurfaceMeasure_iff chart.faceParametrization chart.faceDomain
    chart.isOpen_faceDomain (chart.faceParametrization_smooth.of_le (by simp))
    (fun _ hpoint => chart.faceParametrization_differential_injective hpoint)
    chart.faceParametrization_measurableEmbedding function
  rw [chart.faceParametrization_image] at h
  exact h.trans (integrableOn_congr_fun (fun coordinate hcoordinate => by
    simp only [chart.faceParametrization_areaDensity data hcoordinate, faceParametrization])
    chart.isOpen_faceDomain.measurableSet)

theorem integral_face (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) :
    (∫ point in chart.chart.source ∩ {point : M | chart.chart point 0 = 0},
      function point ∂data.surfaceAreaMeasure) =
    ∫ coordinate in chart.faceDomain,
      Real.sqrt (tangentialMetric (chart.metricInCoordinates data (BoundaryModel.inclusion coordinate))).det *
        function (chart.chart.symm (BoundaryModel.inclusion coordinate)) := by
  have h := data.integral_parametricSurfaceMeasure chart.faceParametrization chart.faceDomain
    chart.isOpen_faceDomain (chart.faceParametrization_smooth.of_le (by simp))
    (fun _ hpoint => chart.faceParametrization_differential_injective hpoint)
    chart.faceParametrization_measurableEmbedding function
  rw [chart.faceParametrization_image] at h
  exact h.trans (setIntegral_congr_fun chart.isOpen_faceDomain.measurableSet
    (fun coordinate hcoordinate => by
      simp only [chart.faceParametrization_areaDensity data hcoordinate, faceParametrization]))

theorem face_test_integrand (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) (test : SpatialPoint → ℝ) {coordinate : SurfacePoint}
    (hcoordinate : coordinate ∈ chart.faceDomain) :
    Real.sqrt (tangentialMetric (chart.metricInCoordinates data (BoundaryModel.inclusion coordinate))).det *
      (test (chart.chart (chart.chart.symm (BoundaryModel.inclusion coordinate))) *
        function (chart.chart.symm (BoundaryModel.inclusion coordinate))) =
    test (BoundaryModel.inclusion coordinate) *
      (Real.sqrt (tangentialMetric (chart.metricInCoordinates data (BoundaryModel.inclusion coordinate))).det *
        function (chart.chart.symm (BoundaryModel.inclusion coordinate))) := by
  rw [chart.chart.right_inv hcoordinate]
  ring

theorem integrable_face_test_iff (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) (test : SpatialPoint → ℝ)
    (htarget : ∀ coordinate, test (BoundaryModel.inclusion coordinate) ≠ 0 →
      BoundaryModel.inclusion coordinate ∈ chart.chart.target) :
    IntegrableOn (fun point => test (chart.chart point) * function point)
      (chart.chart.source ∩ {point : M | chart.chart point 0 = 0}) data.surfaceAreaMeasure ↔
    Integrable (fun coordinate : Fin 2 → ℝ =>
      test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
        (Real.sqrt (tangentialMetric (chart.metricInCoordinates data
          (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))).det *
            function (chart.chart.symm (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))))
      volume := by
  let integrand : SurfacePoint → ℝ := fun coordinate =>
    test (BoundaryModel.inclusion coordinate) *
      (Real.sqrt (tangentialMetric (chart.metricInCoordinates data (BoundaryModel.inclusion coordinate))).det *
        function (chart.chart.symm (BoundaryModel.inclusion coordinate)))
  have h := chart.integrable_face_iff data (fun point => test (chart.chart point) * function point)
  have hcoordinate := integrableOn_congr_fun (μ := (volume : Measure SurfacePoint))
    (fun coordinate hcoordinate => chart.face_test_integrand data function test hcoordinate)
    chart.isOpen_faceDomain.measurableSet
  have hsupport : support integrand ⊆ chart.faceDomain := by
    intro coordinate hcoordinate
    apply htarget coordinate
    intro hzero
    exact (mem_support.mp hcoordinate) (by simp only [integrand, hzero, zero_mul])
  have hfull := integrableOn_iff_integrable_of_support_subset (μ := volume) hsupport
  have hflat := (PiLp.volume_preserving_toLp (Fin 2)).integrable_comp_emb
    (g := integrand) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
  have hface : Integrable integrand volume ↔
      Integrable (fun coordinate : Fin 2 → ℝ =>
        test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
          (Real.sqrt (tangentialMetric (chart.metricInCoordinates data
            (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))).det *
              function (chart.chart.symm (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))))
        volume := by
    simpa only [Function.comp_def, integrand, BoundaryPoint.spatialBoundaryPoint_eq_inclusion]
      using hflat.symm
  exact h.trans (hcoordinate.trans (hfull.trans hface))

theorem integral_face_test (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function : M → ℝ) (test : SpatialPoint → ℝ)
    (htarget : ∀ coordinate, test (BoundaryModel.inclusion coordinate) ≠ 0 →
      BoundaryModel.inclusion coordinate ∈ chart.chart.target) :
    (∫ point in chart.chart.source ∩ {point : M | chart.chart point 0 = 0},
      test (chart.chart point) * function point ∂data.surfaceAreaMeasure) =
    ∫ coordinate : Fin 2 → ℝ,
      test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
        (Real.sqrt (tangentialMetric (chart.metricInCoordinates data
          (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))).det *
            function (chart.chart.symm (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate))) := by
  let integrand : SurfacePoint → ℝ := fun coordinate =>
    test (BoundaryModel.inclusion coordinate) *
      (Real.sqrt (tangentialMetric (chart.metricInCoordinates data (BoundaryModel.inclusion coordinate))).det *
        function (chart.chart.symm (BoundaryModel.inclusion coordinate)))
  have h := chart.integral_face data (fun point => test (chart.chart point) * function point)
  have hcoordinateIntegral :
      (∫ coordinate in chart.faceDomain,
        Real.sqrt (tangentialMetric (chart.metricInCoordinates data (BoundaryModel.inclusion coordinate))).det *
          (test (chart.chart (chart.chart.symm (BoundaryModel.inclusion coordinate))) *
            function (chart.chart.symm (BoundaryModel.inclusion coordinate)))) =
        ∫ coordinate in chart.faceDomain, integrand coordinate :=
    setIntegral_congr_fun chart.isOpen_faceDomain.measurableSet
      (fun coordinate hcoordinate => chart.face_test_integrand data function test hcoordinate)
  have hfull : (∫ coordinate in chart.faceDomain, integrand coordinate) =
      ∫ coordinate, integrand coordinate :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun coordinate hcoordinate => by
      have hzero : test (BoundaryModel.inclusion coordinate) = 0 := by
        by_contra hne
        exact hcoordinate (htarget coordinate hne)
      simp only [integrand, hzero, zero_mul])
  have hflat := (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding integrand
  refine h.trans (hcoordinateIntegral.trans (hfull.trans ?_))
  rw [← hflat]
  apply integral_congr_ae
  exact Eventually.of_forall fun coordinate => by
    simp only [integrand, BoundaryPoint.spatialBoundaryPoint_eq_inclusion]

end

end JSPPenrose.SmoothCoordinateChart
