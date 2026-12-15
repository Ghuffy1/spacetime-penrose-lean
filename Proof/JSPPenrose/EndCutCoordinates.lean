import JSPPenrose.ExhaustionEndDecay

/-! Exact membership in the moving cut and its interior on either end. The zero extension vanishes on the outer sphere. -/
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


omit [T2Space M] in
theorem cut_end_image (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) (R : ℝ) :
    e.chart.IsImage (P.cut R) (closedBall (0:SpatialPoint) R) := by
  intro p hp
  change _ ↔ ¬ ((p∈P.c.chart.source ∧ R<‖P.c.chart p‖) ∨
      (p∈P.b.chart.source ∧ R<‖P.b.chart p‖))
  rcases he with rfl|he
  · have hx := Set.disjoint_left.mp P.geom.disjoint hp
    simp [hp,hx]
  obtain rfl := mem_singleton_iff.mp he
  have hx := Set.disjoint_left.mp P.geom.disjoint.symm hp
  simp [hp,hx]

omit [T2Space M] in
theorem cut_end_inside (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) {R : ℝ} (hR : 0 < R)
    {y : SpatialPoint} (hy : y ∈ e.chart.target) :
    e.chart.symm y ∈ interior (P.cut R) ↔ ‖y‖ < R := by
  have h := (P.cut_end_image e he R).interior
  rw [interior_closedBall (0:SpatialPoint) hR.ne'] at h
  simpa only [e.chart.right_inv hy,mem_ball,dist_zero_right] using (h (e.chart.map_target hy)).symm

variable {P}

theorem Solution.end_vanish (u : P.Solution) (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) (hr : 0 < u.r)
    {y : SpatialPoint} (hy : y ∈ e.chart.target) (h : u.r ≤ ‖y‖) :
    u.zeroFirst (e.chart.symm y) = 0 := by
  by_contra hn
  exact h.not_gt ((P.cut_end_inside e he hr hy).mp (u.zeroFirst_inside _ hn))

theorem Solution.end_agrees (u : P.Solution) (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) {y : SpatialPoint}
    (hy : y ∈ e.chart.target) (h : ‖y‖ ≤ u.r) :
    u.zeroFirst (e.chart.symm y) = u.F (e.chart.symm y) := by
  apply indicator_of_mem
  apply (P.cut_end_image e he u.r (e.chart.map_target hy)).mp
  simpa only [mem_closedBall,dist_zero_right,e.chart.right_inv hy] using h

end JSPPenrose.FixedProfileJet.ExhaustionData
