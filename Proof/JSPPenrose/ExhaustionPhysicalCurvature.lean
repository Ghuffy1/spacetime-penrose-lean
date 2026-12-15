import JSPPenrose.ExhaustionGraphCurvature
import JSPPenrose.ConformalChartCurvature

/-! Scalar curvature of the rescaled solution metric in each regular chart. -/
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

open WarpedGraph CoordinateConformal

omit [T2Space M] in
theorem graph_symmetric (c : SmoothCoordinateChart M) (F Z : M → ℝ)
    (i j : SpatialIndex) :
    (fun y => P.graph c F Z y i j) = (fun y => P.graph c F Z y j i) := by
  funext y
  simp only [graph,metric,Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul]
  rw [c.metricInCoordinates_symmetric data y i j]
  ring

variable {P}

theorem LocalLimit.scaled_curvature (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    let A := P.graph c G.F G.Z
    let t := P.hChart c G.F G.Z
    Real.exp (4*t y) * coordinateScalarCurvature (P.physical c G.F G.Z) y =
      coordinateScalarCurvature A y - 8 * coordinateLaplacian A t y - 8 * gradientPairing A t t y := by
  intro A t
  have h : ∀ᶠ x in 𝓝 y, CoordinateConformal.Regular A t x := by
    filter_upwards [c.chart.open_target.mem_nhds hy] with x hx
    exact ⟨P.graph_pos c _ _ hx,G.graph_C2 hp c hx,G.height_C2 hp c hx⟩
  exact CoordinateConformal.curvature h (P.graph_symmetric c G.F G.Z)

theorem LocalLimit.physical_curvature (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    let g := c.metricInCoordinates data
    let l := P.lapse c G.F G.Z
    let f := G.F ∘ c.chart.symm
    let H := auxiliaryTensor g l f
    let A := P.graph c G.F G.Z
    let t := P.hChart c G.F G.Z
    Real.exp (4*t y) * coordinateScalarCurvature (P.physical c G.F G.Z) y =
      coordinateScalarCurvature g y - (JSPPenrose.tensorNormSq g H y - JSPPenrose.tensorTrace g H y ^ 2) +
      2 * (∑ i, (l y / WarpedGraph.weight g l f y * coordinateGradient g f y i) *
        JSPPenrose.momentumDensity g H y i) -
      8 * coordinateLaplacian A t y - 8 * gradientPairing A t t y := by
  intro g l f H A t
  rw [G.scaled_curvature hp c hy,G.graph_curvature hp c hy]

end JSPPenrose.FixedProfileJet.ExhaustionData
