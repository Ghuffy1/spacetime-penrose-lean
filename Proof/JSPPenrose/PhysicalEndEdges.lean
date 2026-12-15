import JSPPenrose.PhysicalEndDirection
import JSPPenrose.ExteriorAnnulus

/-! Continuity of the Dirichlet datum on closed end annuli with a moving outer edge. -/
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


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {u : ℕ → P.Solution} {x : ℕ → SpatialPoint}


theorem Solution.end_closed (U : P.Solution)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    {y : SpatialPoint} (ht : y ∈ e.chart.target) (hy : ‖y‖ ≤ U.r) :
    e.chart.symm y ∈ P.cut U.r := by
  apply (P.cut_end_image e he U.r (e.chart.map_target ht)).mp
  simpa only [mem_closedBall,dist_zero_right,e.chart.right_inv ht] using hy

theorem Solution.end_zero (U : P.Solution)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M)))
    {y : SpatialPoint} (ht : y ∈ e.chart.target) (hy : ‖y‖ = U.r) (hr : 0 < U.r) :
    U.Z (e.chart.symm y) = 0 := by
  apply (U.equations.zero _ ⟨U.end_closed he ht hy.le,?_⟩).2
  intro h
  exact hy.not_lt ((P.cut_end_inside e he hr ht).mp h)

theorem Solution.end_boundary (U : P.Solution)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) {r : ℝ}
    (hr : 0 < r) (ht : ∀ y : SpatialPoint, r ≤ ‖y‖ → y ∈ e.chart.target) :
    ContinuousOn (U.Z ∘ e.chart.symm) (annulus r U.r) ∧
    ∀ y ∈ annulus r U.r, ‖y‖ = U.r → (U.Z ∘ e.chart.symm) y = 0 := by
  constructor
  · exact U.equations.second_regular.continuousOn.comp
      (e.chart.continuousOn_symm.mono (fun y h => ht y h.1))
      (fun y h => U.end_closed he (ht y h.1) h.2)
  · exact fun y h h' => U.end_zero he (ht y h.1) h' (hr.trans_le (h.1.trans h.2))

end JSPPenrose.FixedProfileJet.ExhaustionData
