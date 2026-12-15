import JSPPenrose.ExhaustionWarpedMetric
import JSPPenrose.WarpedGraphScalarIdentity

/-! Both scalar curvature identities for the graph of the actual solution, before conformal rescaling. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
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


open WarpedGraph
variable {P}

theorem LocalLimit.graph_curvature (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    let g := c.metricInCoordinates data
    let l := P.lapse c G.F G.Z
    let f := G.F ∘ c.chart.symm
    let H := auxiliaryTensor g l f
    coordinateScalarCurvature (P.graph c G.F G.Z) y =
      coordinateScalarCurvature g y - (JSPPenrose.tensorNormSq g H y - JSPPenrose.tensorTrace g H y ^ 2) +
      2 * ∑ i, (l y / WarpedGraph.weight g l f y * coordinateGradient g f y i) * JSPPenrose.momentumDensity g H y i := by
  intro g l f H
  exact scalarCurvature_identity g l f (region := c.chart.target) c.chart.open_target hy
    (fun _ ht => c.metricInCoordinates_posDef data ht)
    (fun i j => funext fun x => c.metricInCoordinates_symmetric data x i j)
    (fun _ ht => (c.metricInCoordinates_contDiffAt data ht).of_le (by norm_num))
    (fun _ ht => G.lapse_C2 hp c ht) (fun _ ht => G.C3_chart hp c ht)

theorem LocalLimit.graph_curvature_weighted (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    let g := c.metricInCoordinates data
    let l := P.lapse c G.F G.Z
    let f := G.F ∘ c.chart.symm
    let H := auxiliaryTensor g l f
    lapseWeight g l f y * coordinateScalarCurvature (P.graph c G.F G.Z) y =
      lapseWeight g l f y * (coordinateScalarCurvature g y + JSPPenrose.tensorNormSq g H y -
        JSPPenrose.tensorTrace g H y ^ 2) +
      2 * covectorDivergence g (tensorVectorCovector (traceReverse g H) (shiftVector g l f)) y := by
  intro g l f H
  exact weighted_scalarCurvature_identity g l f (region := c.chart.target) c.chart.open_target hy
    (fun _ ht => c.metricInCoordinates_posDef data ht)
    (fun i j => funext fun x => c.metricInCoordinates_symmetric data x i j)
    (fun _ ht => (c.metricInCoordinates_contDiffAt data ht).of_le (by norm_num))
    (fun _ ht => G.lapse_C2 hp c ht) (fun _ ht => G.C3_chart hp c ht)

end JSPPenrose.FixedProfileJet.ExhaustionData
