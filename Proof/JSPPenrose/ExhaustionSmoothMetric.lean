import JSPPenrose.ExhaustionSmooth
import JSPPenrose.ExhaustionWarpedMetric

/-! Smooth height, lapse and metric of the physical deformation, including across the reflection locus. -/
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


open WarpedGraph
variable {P}

theorem LocalLimit.smooth_chart (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    ContDiffAt ℝ (⊤:ℕ∞) (G.F ∘ c.chart.symm) y ∧
      ContDiffAt ℝ (⊤:ℕ∞) (G.Z ∘ c.chart.symm) y := by
  have inv := c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds hy)
  exact ⟨(((G.smooth hp).1 _).comp y inv).contDiffAt,
    (((G.smooth hp).2 _).comp y inv).contDiffAt⟩

theorem LocalLimit.smooth_height_chart (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    ContDiffAt ℝ (⊤:ℕ∞) (P.hChart c G.F G.Z) y := by
  let q := fieldFluxState (G.F ∘ c.chart.symm) (G.Z ∘ c.chart.symm)
  obtain ⟨cf,cz⟩ := G.smooth_chart hp c hy
  have hq : ContDiffAt ℝ (⊤:ℕ∞) q y :=
    contDiffAt_id.prodMk (cz.prodMk (cf.fderiv_right (by simp)))
  have ht := state_height_contDiffAt c data P.n P.positive (q y) hy
  apply (ht.comp y hq).congr_of_eventuallyEq
  filter_upwards [c.chart.open_target.mem_nhds hy] with x hx
  exact P.height_eq_state c G.F G.Z hx ((G.regular.1 _).mdifferentiableAt one_ne_zero)

theorem LocalLimit.smooth_height (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) (⊤:ℕ∞) (P.height G.F G.Z) := by
  intro p
  obtain ⟨c,_,_,_,src,_,_,_⟩ := exists_slope_aligned_normal_chart data
    (fun _ : M => (0:ℝ)) p (P.geom.interior p) mdifferentiableAt_const
  have h := G.smooth_height_chart hp c (c.chart.map_source src)
  have chart := c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds src)
  apply (h.contMDiffAt.comp p chart).congr_of_eventuallyEq
  filter_upwards [c.chart.open_source.mem_nhds src] with x hx
  simp only [hChart,Function.comp_apply,c.chart.left_inv hx]

theorem LocalLimit.smooth_lapse (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    ContDiffAt ℝ (⊤:ℕ∞) (P.lapse c G.F G.Z) y :=
  (profileLapse_contDiff P.n).contDiffAt.comp y (G.smooth_height_chart hp c hy)

theorem LocalLimit.smooth_graph (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    ContDiffAt ℝ (⊤:ℕ∞) (P.graph c G.F G.Z) y := by
  apply contDiffAt_infty.mpr
  intro n
  exact metric_contDiffAt_order n _ _ _
    (contDiffAt_infty.mp (c.metricInCoordinates_contDiffAt data hy) n)
    (contDiffAt_infty.mp (G.smooth_lapse hp c hy) n)
    (contDiffAt_infty.mp (G.smooth_chart hp c hy).1 (n+1))

theorem LocalLimit.smooth_physical (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    ContDiffAt ℝ (⊤:ℕ∞) (P.physical c G.F G.Z) y :=
  (contDiffAt_const.mul (G.smooth_height_chart hp c hy)).exp.smul (G.smooth_graph hp c hy)

end JSPPenrose.FixedProfileJet.ExhaustionData
