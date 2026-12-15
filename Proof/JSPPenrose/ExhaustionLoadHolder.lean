import JSPPenrose.ExhaustionHolderJet
import JSPPenrose.ExhaustionChartLoad

/-! Hölder regularity of the full second source with a smooth penalty, including all second-derivative terms. -/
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

variable {P}

theorem LocalLimit.bulk_holder (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    {R : ℝ} (hR : 0 < R) (ht : closedBall (0:SpatialPoint) R ⊆ c.chart.target)
    (hf : JetConvergence (fun n => (G.u n).F ∘ c.chart.symm) (G.F ∘ c.chart.symm) R)
    (hz : JetConvergence (fun n => (G.u n).Z ∘ c.chart.symm) (G.Z ∘ c.chart.symm) R) :
    HolderAtZero (P.chartBulk c G.F G.Z) := by
  let jet := chartFirstJet c data G.F G.Z
  have hj : HolderAtZero (fun x => (x,jet x)) :=
    (holder_of_C1 (u:=fun x => x) contDiffAt_id).pair (G.holder_jet c hR ht hf hz)
  have h0 := ht (mem_closedBall_self hR.le)
  apply (hj.comp ((P.jetLoad_smooth c hp (0,jet 0) h0).of_le (by simp))).congr
  have b := (P.chartBulk_eq c (Subset.rfl : c.chart.target ⊆ c.chart.target)
    G.F G.Z (fun _ _ => G.first_equation.1 _) (fun _ _ => G.regular.2 _)).2
  filter_upwards [c.chart.open_target.mem_nhds h0] with x hx
  exact (b x hx).trans (P.weighted_eq_jetSource c hx G.F G.Z (G.first_equation.1 _) (G.regular.2 _))

end JSPPenrose.FixedProfileJet.ExhaustionData
