import JSPPenrose.LinearClassicalHolder
import JSPPenrose.ExhaustionClassicalSecond

/-! Interior Hölder continuity of the second derivatives of the second field on the double. -/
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

theorem LocalLimit.second_holder (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    {R : ℝ} (hR : 0 < R) (ht : closedBall (0:SpatialPoint) R ⊆ c.chart.target)
    (hf : JetConvergence (fun n => (G.u n).F ∘ c.chart.symm) (G.F ∘ c.chart.symm) R)
    (hz : JetConvergence (fun n => (G.u n).Z ∘ c.chart.symm) (G.Z ∘ c.chart.symm) R)
    (i : SpatialIndex) : HolderAtZero (_root_.gradient (partialD i (G.Z ∘ c.chart.symm))) := by
  let f := G.F ∘ c.chart.symm
  let z := G.Z ∘ c.chart.symm
  have h0 := ht (mem_closedBall_self hR.le)
  have cf := c.scalar_contDiffAt_of_contMDiffAt_two G.F h0 (G.first_equation.1 _)
  have cz := c.scalar_contDiffAt_of_contMDiffAt_two G.Z h0 (G.second_C2 hp _)
  obtain ⟨ha,hb⟩ := P.second_fields_holder c f z h0
    (firstHolder_fderiv cf (G.first_holder c hR ht hf hz)) (firstHolder_of_C2 cz)
  refine linear_classical_holder ha hb cz (G.bulk_holder c hp hR ht hf hz)
    (c.chart.open_target.mem_nhds h0) (fun _ hx => P.secondMatrix_positive c f z hx) ?_ i
  intro r _ sub φ hφ
  have test := G.second_equation c (fun p _ => P.geom.interior p) (ball 0 r)
    isOpen_ball (ball_subset_closedBall.trans sub) (fun y _ =>
      ⟨by simp,P.geom.interior _⟩) φ hφ.1 hφ.2.1 hφ.2.2
  refine Eq.trans (Finset.sum_congr rfl ?_) test
  intro k _
  apply setIntegral_congr_fun isOpen_ball.measurableSet
  intro y hy
  exact congrArg (fun v => v * partialDerivative k φ y)
    (P.second_linear_flux c G.F G.Z k (sub (ball_subset_closedBall hy))).symm

end JSPPenrose.FixedProfileJet.ExhaustionData
