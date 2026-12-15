import JSPPenrose.PhysicalCutJet

/-! The actual right hand side of the second equation is locally Hölder on each cut. -/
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

theorem Solution.bulk_holder (G : P.Solution) (c : SmoothCoordinateChart M)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    {R : ℝ} (hR : 0 < R) (ht : closedBall (0:SpatialPoint) R ⊆ c.chart.target)
    (hi : MapsTo c.chart.symm (closedBall 0 R) (interior (P.cut G.r)))
    (hf : CutField (G.F ∘ c.chart.symm) R)
    (hz : CutField (G.Z ∘ c.chart.symm) R) :
    HolderAtZero (P.chartBulk c G.F G.Z) := by
  let jet := chartFirstJet c data G.F G.Z
  have hj : HolderAtZero (fun x => (x,jet x)) :=
    (holder_of_C1 (u:=fun x => x) contDiffAt_id).pair (G.holder_jet c hR ht hi hf hz)
  have h0 := ht (mem_closedBall_self hR.le)
  apply (hj.comp ((P.jetLoad_smooth c hp (0,jet 0) h0).of_le (by simp))).congr
  have b := (P.chartBulk_eq c ht
    G.F G.Z (fun _ h => G.first_two (hi h)) (fun _ h => G.second_one (hi h))).2
  filter_upwards [closedBall_mem_nhds (0:SpatialPoint) hR] with x hx
  exact (b x hx).trans (P.weighted_eq_jetSource c (ht hx) G.F G.Z (G.first_two (hi hx)) (G.second_one (hi hx)))

end JSPPenrose.FixedProfileJet.ExhaustionData
