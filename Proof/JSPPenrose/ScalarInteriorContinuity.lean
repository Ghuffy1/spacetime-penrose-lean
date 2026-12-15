import JSPPenrose.ScalarChartEquation
import JSPPenrose.CapillaryDefect
import JSPPenrose.LinearRechartedMetric

/-! The coordinate Hessians of the first solutions vary strongly in local L², for both the prescription and the homotopy parameter. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ScalarInteriorContinuityMeas : MeasurableSpace M := borel M
local instance ScalarInteriorContinuityBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian CoupledWarp
variable [ConnectedSpace M]

def hessianError (e : SmoothCoordinateChart M) (i j : ℝ × A.Input) (x : SpatialPoint) :=
  weakHessianSquare (fun k l y => classicalSecond (A.chartScalar e j) k l y -
    classicalSecond (A.chartScalar e i) k l y) x

theorem scalar_hessian_normalized_patch (e : SmoothCoordinateChart M) (p : SpatialPoint)
    (norm : e.metricInCoordinates data p = 1) (R : ℝ) (hR : 0 < R)
    (ht : closedBall p R ⊆ e.chart.target)
    (hi : ∀ x ∈ closedBall p R, e.chart.symm x ∈ interior A.cut) (i : ℝ × A.Input) :
    ∃ r > (0:ℝ), r < R ∧ Tendsto (fun j => ∫ x in ball p r, A.hessianError e i j x) (𝓝 i) (𝓝 0) := by
  obtain ⟨val,grad,coeff,eq⟩ := A.chart_scalar_data e (isCompact_closedBall _ _) ht hi
  exact local_cordes_continuity i p R hR (A.chartScalar e) (A.chartPrincipal e)
    (fun j x hx => A.chart_scalar_regular e j (ht hx) (hi x hx)) val grad coeff eq
    (capillary_defect_at_center A.n A.positive _ _ _ p norm)

theorem scalar_hessian_continuity (i : ℝ × A.Input) (p : M) (hp : p ∈ interior A.cut) :
    ∃ e : SmoothCoordinateChart M, p ∈ e.chart.source ∧ e.chart p = 0 ∧
      ∃ r > (0:ℝ), closedBall (0 : SpatialPoint) r ⊆ e.chart.target ∧
      (∀ x ∈ closedBall (0 : SpatialPoint) r, e.chart.symm x ∈ interior A.cut) ∧
      Tendsto (fun j => ∫ x in ball (0:SpatialPoint) r, A.hessianError e i j x) (𝓝 i) (𝓝 0) := by
  let c := interiorSmoothCoordinateChart p
  have src : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source (A.geom.interior p)
  let e := c.normalizeCenter data (c.chart p) (c.chart.map_source src)
  have hs : p ∈ e.chart.source := by
    change p ∈ (c.linearChange (c.chart p) _).chart.source
    rwa [c.linearChange_source]
  have he : e.chart p = 0 := by
    change CoupledWarp.faceMetricWhitening (c.metricInCoordinates data (c.chart p))
      (c.metricInCoordinates_posDef data (c.chart.map_source src)) (c.chart p - c.chart p) = 0
    rw [sub_self,map_zero]
  have hg : e.metricInCoordinates data 0 = 1 := c.normalizeCenter_metric data _ _
  have target := e.chart.open_target.mem_nhds (e.chart.map_source hs)
  have pre : e.chart.symm ⁻¹' interior A.cut ∈ 𝓝 (e.chart p) :=
    e.chart.tendsto_symm hs (isOpen_interior.mem_nhds hp)
  rw [he] at pre target
  obtain ⟨R,hR,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem target pre)
  obtain ⟨r,hr,hrR,limit⟩ := A.scalar_hessian_normalized_patch e 0 hg R hR
    (fun x hx => (sub hx).1) (fun x hx => (sub hx).2) i
  have sm := (closedBall_subset_closedBall (x := (0 : SpatialPoint)) hrR.le).trans sub
  exact ⟨e,hs,he,r,hr,fun x hx => (sm hx).1,fun x hx => (sm hx).2,limit⟩

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
