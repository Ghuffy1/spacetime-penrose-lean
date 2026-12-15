module

public import JSPPenrose.ArtificialSphereCoordinates
public import JSPPenrose.InteriorEllipticChart
public import JSPPenrose.InverseMetric

/-!
The metric on a smooth Euclidean chart determines a smooth shear near
its zero-height center. The refined chart preserves the normal coordinate
and its inverse metric has zero mixed normal-tangential entries on the face.
The construction applies to the artificial sphere inside the manifold.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold Matrix Metric Set
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

namespace JSPPenrose.SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_orthogonalized_chart
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (center : M) (hcenter : center ∈ chart.chart.source)
    (hzero : chart.chart center 0 = 0) :
    ∃ refined : SmoothCoordinateChart M,
      center ∈ refined.chart.source ∧
      refined.chart center = chart.chart center ∧
      refined.chart.source ⊆ chart.chart.source ∧
      (∀ point ∈ refined.chart.source, refined.chart point 0 = chart.chart point 0) ∧
      (∀ point ∈ refined.chart.target, point 0 = 0 →
        (∀ row, row ≠ 0 → (refined.metricInCoordinates data point)⁻¹ row 0 = 0) ∧
        (∀ column, column ≠ 0 → (refined.metricInCoordinates data point)⁻¹ 0 column = 0)) := by
  let metric := chart.metricInCoordinates data
  let inverseMetric : TensorField := fun point => (metric point)⁻¹
  let coefficient := BoundaryShear.boundaryCoefficient 0 inverseMetric
  let base := chart.chart center
  have hbase : base ∈ chart.chart.target := chart.chart.map_source hcenter
  have hregion (point : SpatialPoint) (hpoint : point ∈ chart.chart.target) :
      chart.chart.target ∈ 𝓝[{other : SpatialPoint | 0 ≤ other 0}] point :=
    mem_nhdsWithin_of_mem_nhds (chart.chart.open_target.mem_nhds hpoint)
  have hinverseMetric (row column : SpatialIndex) :
      ContDiffOn ℝ ∞ (fun point => inverseMetric point row column) chart.chart.target := by
    intro point hpoint
    have hregular : ContDiffAt ℝ ∞ inverseMetric point :=
      contDiffAt_tensor_inverse (chart.metricInCoordinates_contDiffAt data hpoint)
        (chart.metricInCoordinates_posDef data hpoint).det_pos.ne'
    exact ((tensorEntryMap row column).contDiff.contDiffAt.comp point hregular).contDiffWithinAt
  have hpositive (point : SpatialPoint) (hpoint : point ∈ chart.chart.target) :
      (inverseMetric point).PosDef := (chart.metricInCoordinates_posDef data hpoint).inv
  obtain ⟨original, hbaseSource, _hbaseTarget, hprojected, hformula,
      hforward, hinverse, _hnormal, hinverseNormal, _hmixed⟩ :=
    BoundaryShear.exists_smooth_orthogonalizing_chart 0 hregion hinverseMetric hpositive hbase hzero
  have hfixed : original base = base := by
    rw [hformula]
    exact BoundaryShear.shearMap_fix_interface 0 coefficient base hzero
  let allowed := original.source ∩ original ⁻¹' chart.chart.target
  have hallowed : IsOpen allowed := original.isOpen_inter_preimage chart.chart.open_target
  let change := original.restrOpen allowed hallowed
  have hchangeSource : base ∈ change.source := by
    refine ⟨hbaseSource, hbaseSource, ?_⟩
    change original base ∈ chart.chart.target
    rw [hfixed]
    exact hbase
  have hchangeFixed : change base = base := hfixed
  have hchangeTarget : base ∈ change.target := by
    simpa only [hchangeFixed] using change.map_source hchangeSource
  have hchangeFormula : (change : SpatialPoint → SpatialPoint) =
      BoundaryShear.shearMap 0 coefficient := hformula
  have hchangeForward : ContDiffOn ℝ ∞ change change.source :=
    hforward.mono inter_subset_left
  have hchangeInverse : ContDiffOn ℝ ∞ change.symm change.target :=
    hinverse.mono (fun _ hpoint => hpoint.1)
  have hcoefficient : ContDiffOn ℝ ∞ coefficient
      (NeumannReflection.normalProjection 0 ⁻¹' chart.chart.target) :=
    BoundaryShear.boundaryCoefficient_contDiffOn 0 hregion hinverseMetric
      (fun point hpoint => (hpositive point hpoint).diag_pos)
  let refined := chart.changeCoordinates change hchangeForward hchangeInverse
  have hrefinedSource : center ∈ refined.chart.source := ⟨hcenter, hchangeTarget⟩
  have hrefinedCenter : refined.chart center = chart.chart center := by
    change change.symm base = base
    calc
      change.symm base = change.symm (change base) := congrArg change.symm hchangeFixed.symm
      _ = base := change.left_inv hchangeSource
  refine ⟨refined, hrefinedSource, hrefinedCenter, inter_subset_left, ?_, ?_⟩
  · intro point hpoint
    change change.symm (chart.chart point) 0 = chart.chart point 0
    exact hinverseNormal _ hpoint.2.1
  · intro point hpoint hface
    have hchangePoint : point ∈ change.source := hpoint.1
    have hpointOld : point ∈ chart.chart.target := by
      have h := hpoint.2
      change change point ∈ chart.chart.target at h
      rwa [hchangeFormula, BoundaryShear.shearMap_fix_interface 0 coefficient point hface] at h
    have hregular : DifferentiableAt ℝ coefficient point :=
      ((hcoefficient point (hprojected hchangePoint.1)).contDiffAt
        ((BoundaryShear.normalProjection_preimage_open 0 hregion).mem_nhds
          (hprojected hchangePoint.1))).differentiableAt (by simp)
    have hderivative : fderiv ℝ change point = BoundaryShear.shearDerivative 0 coefficient point := by
      rw [hchangeFormula]
      exact (BoundaryShear.shearMap_hasFDerivAt 0 hregular).fderiv
    have hmetric : refined.metricInCoordinates data point =
        BoundaryShear.pulledBackMetric 0 coefficient metric point := by
      rw [show refined = chart.changeCoordinates change hchangeForward hchangeInverse from rfl,
        chart.changeCoordinates_metric data change hchangeForward hchangeInverse hpoint,
        hderivative]
      change _ = _ * metric (BoundaryShear.shearMap 0 coefficient point) * _
      rw [hchangeFormula]
    rw [hmetric]
    exact BoundaryShear.actual_pulledBackMetric_inverse_mixed_zero 0 metric hface
      (chart.metricInCoordinates_posDef data hpointOld)

end JSPPenrose.SmoothCoordinateChart

namespace JSPPenrose.ArtificialSphereCoordinates

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_orthogonalized_sphere_chart
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (radius : ℝ) (hlarge : endChart.radius < radius)
    (center : SpatialPoint) (hcenter : ‖center‖ = radius) :
    ∃ chart : SmoothCoordinateChart M, ∃ coordinateRadius : ℝ,
      0 < coordinateRadius ∧
      endChart.chart.symm center ∈ chart.chart.source ∧
      chart.chart (endChart.chart.symm center) = 0 ∧
      closedBall (0 : SpatialPoint) coordinateRadius ⊆ chart.chart.target ∧
      chart.chart.source ⊆ endChart.chart.source ∧
      (∀ point ∈ chart.chart.source,
        point ∈ interior ((endChart.outerTail radius)ᶜ) ↔ 0 < chart.chart point 0) ∧
      (∀ point ∈ chart.chart.source,
        ‖endChart.chart point‖ = radius ↔ chart.chart point 0 = 0) ∧
      (∀ point ∈ chart.chart.target, point 0 = 0 →
        (∀ row, row ≠ 0 → (chart.metricInCoordinates data point)⁻¹ row 0 = 0) ∧
        (∀ column, column ≠ 0 → (chart.metricInCoordinates data point)⁻¹ 0 column = 0)) := by
  obtain ⟨original, _oldRadius, _hOldRadius, hcenterSource, hcenterZero,
      _hOldBall, hsource, hside, hface⟩ :=
    exists_smooth_artificial_sphere_chart endChart radius hlarge center hcenter
  have hzero : original.chart (endChart.chart.symm center) 0 = 0 := by
    rw [hcenterZero] <;> rfl
  obtain ⟨chart, hnewSource, hnewCenter, hnewSubset, hnormal, hmixed⟩ :=
    original.exists_orthogonalized_chart data (endChart.chart.symm center) hcenterSource hzero
  have hnewZero : chart.chart (endChart.chart.symm center) = 0 := hnewCenter.trans hcenterZero
  have hzeroTarget : (0 : SpatialPoint) ∈ chart.chart.target := by
    rw [← hnewZero]
    exact chart.chart.map_source hnewSource
  obtain ⟨coordinateRadius, hcoordinateRadius, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (chart.chart.open_target.mem_nhds hzeroTarget)
  refine ⟨chart, coordinateRadius, hcoordinateRadius, hnewSource, hnewZero, hball,
    hnewSubset.trans hsource, ?_, ?_, hmixed⟩
  · intro point hpoint
    rw [hnormal point hpoint]
    exact hside point (hnewSubset hpoint)
  · intro point hpoint
    rw [hnormal point hpoint]
    exact hface point (hnewSubset hpoint)

end JSPPenrose.ArtificialSphereCoordinates
