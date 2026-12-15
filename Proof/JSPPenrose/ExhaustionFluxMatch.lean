import JSPPenrose.ExhaustionDeformationSystem
import JSPPenrose.DeformationFluxMatch

/-! The current built from the graph and curvature tensors is exactly the flux of the second equation on each chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem

open Deformation
variable {P}

theorem LocalLimit.system_jet (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {x : SpatialPoint} (hx : x ∈ c.chart.target) :
    (G.system c).jet x = joinChartJet (c.metricInCoordinates data)
      (G.F ∘ c.chart.symm) (G.Z ∘ c.chart.symm) x :=
  chart_first_jet_eq_local_jet c data G.F G.Z x
    (c.scalar_contDiffAt_of_contMDiffAt_two G.F hx (G.first_equation.1 _))

theorem LocalLimit.system_flux (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {x : SpatialPoint} (hx : x ∈ c.chart.target) :
    (G.system c).flux x = (fun k => P.chartFlux c G.F G.Z k x) := by
  rw [(G.system_patch hp c hx).flux_eq]
  funext k
  unfold Deformation.System.jetFlux Deformation.System.principal Deformation.System.u
  rw [G.system_jet c hx]
  rfl

theorem LocalLimit.system_div (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {x : SpatialPoint} (hx : x ∈ c.chart.target) :
    Deformation.div (G.system c).flux x = P.chartBulk c G.F G.Z x := by
  have h : (G.system c).flux =ᶠ[𝓝 x] (fun y k => P.chartFlux c G.F G.Z k y) := by
    filter_upwards [c.chart.open_target.mem_nhds hx] with y hy
    exact G.system_flux hp c hy
  have d := (G.system_patch hp c hx).flux_diff.differentiableAt
  have eq := G.classical_second hp c hx
  rw [spatialDivergence_eq_sum_partial (d.congr_of_eventuallyEq h.symm)] at eq
  exact (div_congr h).trans eq

end JSPPenrose.FixedProfileJet.ExhaustionData
