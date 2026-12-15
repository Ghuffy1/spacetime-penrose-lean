module

public import JSPPenrose.BoundaryManifold
public import JSPPenrose.RiemannianLipschitz
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
The original compact boundary has positive area whenever it is nonempty.
A local boundary chart maps part of the boundary onto a neighborhood in
the two-dimensional model. The ambient chart and its linear projection
are Lipschitz for the original Riemannian distance.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance boundaryAreaMeasurableSpace : MeasurableSpace M := borel M
local instance boundaryAreaBorelSpace : BorelSpace M := ⟨rfl⟩

theorem boundary_areaMeasure_pos (data : SmoothInitialData M)
    (hboundary : ((𝓡∂ 3).boundary M).Nonempty) :
    0 < data.surfaceAreaMeasure ((𝓡∂ 3).boundary M) := by
  obtain ⟨point, hpoint⟩ := hboundary
  let center : BoundaryPoint M := ⟨point, hpoint⟩
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := data.metricEMetricSpace
  obtain ⟨constant, _hconstant, neighborhood, hneighborhood, _hsource, hlipschitz⟩ :=
    RiemannianVolume.extChart_lipschitzOn_nhds (I := 𝓡∂ 3) center.val
  let boundaryPart := neighborhood ∩ (𝓡∂ 3).boundary M
  let projection : M → SurfacePoint :=
    BoundaryModel.projection ∘ extChartAt (𝓡∂ 3) center.val
  have hprojection : LipschitzOnWith (‖BoundaryModel.projection‖₊ * constant)
      projection boundaryPart :=
    BoundaryModel.projection.lipschitzWith.comp_lipschitzOnWith
      (hlipschitz.mono inter_subset_left)
  have hrelative : (Subtype.val : BoundaryPoint M → M) ⁻¹' neighborhood ∈ 𝓝 center :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hneighborhood
  have hchartNeighborhood : (BoundaryPoint.chart center) ''
      ((Subtype.val : BoundaryPoint M → M) ⁻¹' neighborhood) ∈
      𝓝 (BoundaryPoint.chart center center) :=
    (BoundaryPoint.chart center).image_mem_nhds (BoundaryPoint.mem_chart_source center) hrelative
  have himage : (BoundaryPoint.chart center) ''
      ((Subtype.val : BoundaryPoint M → M) ⁻¹' neighborhood) ⊆ projection '' boundaryPart := by
    rintro coordinate ⟨boundaryPoint, hmember, rfl⟩
    refine ⟨boundaryPoint.val, ⟨hmember, boundaryPoint.property⟩, ?_⟩
    rfl
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp hchartNeighborhood
  have hpositive : 0 < (MeasureTheory.volume : Measure SurfacePoint) (projection '' boundaryPart) :=
    (measure_ball_pos (MeasureTheory.volume : Measure SurfacePoint) (BoundaryPoint.chart center center) hradius).trans_le
      (measure_mono (hball.trans himage))
  have hmeasure : (MeasureTheory.volume : Measure SurfacePoint) (projection '' boundaryPart) ≤
      ((‖BoundaryModel.projection‖₊ * constant : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) *
        data.surfaceAreaMeasure boundaryPart := by
    simpa only [GeometricMeasure.euclidean_eq_volume, surfaceAreaMeasure, Nat.cast_ofNat] using
      (GeometricMeasure.lipschitzOn_image_le 2 hprojection)
  apply pos_iff_ne_zero.mpr
  intro hzero
  have hpartZero : data.surfaceAreaMeasure boundaryPart = 0 :=
    measure_mono_null inter_subset_right hzero
  rw [hpartZero, mul_zero] at hmeasure
  exact (not_le_of_gt hpositive) hmeasure

theorem boundary_realArea_pos (data : SmoothInitialData M)
    (hboundary : ((𝓡∂ 3).boundary M).Nonempty) :
    0 < data.boundarySurface.realArea data := by
  have harea : 0 < data.boundarySurface.area data := by
    rw [ClosedSurface.area_eq]
    exact data.boundary_areaMeasure_pos hboundary
  exact ENNReal.toReal_pos harea.ne' (data.boundarySurface.area_lt_top data).ne

end

end JSPPenrose.SmoothInitialData
