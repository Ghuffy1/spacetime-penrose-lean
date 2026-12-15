import JSPPenrose.SchwarzExampleBase
import JSPPenrose.SchwarzExampleChart
import JSPPenrose.LocalCoordinateScalarCurvature
import JSPPenrose.CoordinateConstraintLocality
import JSPPenrose.ContractionRegularity
import JSPPenrose.InteriorConnectivity

/-! Flatness throughout the Euclidean seed including its boundary and any compact component. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)

variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

namespace Base
variable (B : Base X) {p : X} {y : V}

theorem openChart {p : X} (hc : p ∈ B.C) (hi : p ∈ (I₃).interior X) :
    p ∈ B.e.chart.source := by
  rw [B.e.chart_source,B.core]
  exact fun h => h.elim (((I₃).isInteriorPoint_iff_not_isBoundaryPoint p).mp hi) (fun f => f hc)

theorem toClosure {p : X} (hp : p ∈ B.C) : p ∈ closure B.e.chart.source := by
  apply _root_.mem_closure_iff.mpr
  intro U ho hu
  obtain ⟨q,⟨hqu,hqc⟩,hqi⟩ := dense_iff_inter_open.mp
    (manifoldInterior_dense (M:=X)) (U ∩ B.C) (ho.inter B.clopen.isOpen) ⟨p,hu,hp⟩
  exact ⟨q,hqu,B.openChart hqc hqi⟩

theorem flat_germ {z : V} (hz : z ∈ B.e.chart.target) :
    B.e.metricInCoordinates B.flat =ᶠ[𝓝 z] fun _ => 1 := by
  filter_upwards [B.e.chart.open_target.mem_nhds hz] with y hy
  exact B.flatCoords hy

theorem flatCurvature (p : X) : B.flat.scalarCurvature p = 0 := by
  have aux (c : SmoothCoordinateChart X) (hc : p ∈ c.chart.source)
      (he : ∀ z ∈ c.chart.target, c.metricInCoordinates B.flat z = 1) :
      B.flat.scalarCurvature p = 0 := by
    have ht := c.chart.map_source hc
    have hh : c.metricInCoordinates B.flat =ᶠ[𝓝 (c.chart p)] fun _ => 1 := by
      filter_upwards [c.chart.open_target.mem_nhds ht] with z hz
      exact he z hz
    have h := c.scalarCurvature_eq_coordinates B.flat ht
    rw [c.chart.left_inv hc,coordinateScalarCurvature_congr hh,coordinateScalarCurvature_const] at h
    exact h
  have same : EqOn B.flat.scalarCurvature (fun _ => (0:ℝ)) B.e.chart.source := by
    intro t ht
    have hy := B.e.chart.map_source ht
    have v := B.e.scalarCurvature_eq_coordinates B.flat hy
    rw [B.e.chart.left_inv ht, coordinateScalarCurvature_congr (B.flat_germ hy),
      coordinateScalarCurvature_const] at v
    exact v
  by_cases hc : p ∈ B.C
  · exact same.closure B.flat.scalarCurvature_smooth.continuous continuous_const (B.toClosure hc)
  obtain ⟨c,hc',he⟩ := B.localFlat p hc
  exact aux c hc' he
end Base

end SchwarzExample

end JSPPenrose.FixedProfileJet.ExhaustionData
