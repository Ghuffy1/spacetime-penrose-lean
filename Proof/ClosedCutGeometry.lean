import TwoEndedOuterUnique
import TwoEndTruncationExhaustion

/-! Regular closedness of a two-ended truncation with positive radii. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.OuterAtlas
open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
private theorem in_closure_at_end (c b : SmoothCoordinateChart M) (disj : Disjoint c.chart.source b.chart.source)
    (R T : ℝ) (hR : 0<R) {x : M} (hx : x∈c.chart.source) (hD : x∈twoEndTruncation c b R T) :
    x∈closure (interior (twoEndTruncation c b R T)) := by
  let D := twoEndTruncation c b R T
  let U := c.chart.source ∩ c.chart ⁻¹' ball (0:SpatialPoint) R
  have inside (q : M) (hq : q∈c.chart.source) : q∈D ↔ ‖c.chart q‖≤R := by
    have other := Set.disjoint_left.mp disj hq
    change ¬((q∈c.chart.source ∧ R<‖c.chart q‖) ∨ (q∈b.chart.source ∧ T<‖b.chart q‖)) ↔ _
    simp [hq,other]
  have opened : IsOpen U := c.chart.continuousOn.isOpen_inter_preimage c.chart.open_source isOpen_ball
  have Uinside : U⊆interior D := interior_maximal (fun q hq => (inside q hq.1).mpr
    (by exact ((mem_ball_zero_iff.mp hq.2)).le)) opened
  have limit : c.chart x∈closure (c.chart.target ∩ ball (0:SpatialPoint) R) := by
    apply c.chart.open_target.inter_closure
    refine ⟨c.chart.map_source hx,?_⟩
    rw [closure_ball _ hR.ne']
    simpa only [mem_closedBall,dist_zero_right] using (inside x hx).mp hD
  have inverse : c.chart.symm '' (c.chart.target ∩ ball (0:SpatialPoint) R)⊆interior D := by
    rintro _ ⟨y,⟨ht,hy⟩,rfl⟩
    exact Uinside ⟨c.chart.map_target ht,by simpa only [mem_preimage,c.chart.right_inv ht] using hy⟩
  have image : c.chart.symm (c.chart x)∈closure (c.chart.symm '' (c.chart.target ∩ ball (0:SpatialPoint) R)) :=
    ((c.chart.symm.continuousOn _ (c.chart.map_source hx)).mono inter_subset_left).mem_closure_image limit
  simpa only [c.chart.left_inv hx] using closure_mono inverse image

/-- The outer Dirichlet spheres are approached from the interior of the actual cut. -/
theorem two_end_closure_interior (c b : SmoothCoordinateChart M) (disj : Disjoint c.chart.source b.chart.source)
    (R T : ℝ) (hR : 0<R) (hT : 0<T)
    (core : (c.chart.source ∪ b.chart.source)ᶜ⊆interior (twoEndTruncation c b R T)) :
    closure (interior (twoEndTruncation c b R T))=twoEndTruncation c b R T := by
  have op (a : SmoothCoordinateChart M) (r : ℝ) : IsOpen (chartOuterTail a r) :=
    a.chart.continuousOn.isOpen_inter_preimage a.chart.open_source (isOpen_lt continuous_const continuous_norm)
  have closedD : IsClosed (twoEndTruncation c b R T) := ((op c R).union (op b T)).isClosed_compl
  apply Subset.antisymm (closure_minimal interior_subset closedD)
  intro x hx
  by_cases hc : x∈c.chart.source
  · exact in_closure_at_end c b disj R T hR hc hx
  by_cases hb : x∈b.chart.source
  · rw [twoEndTruncation_comm] at hx ⊢
    exact in_closure_at_end b c disj.symm T R hT hb hx
  exact subset_closure (core (fun h => h.elim hc hb))
end JSPPenrose.OuterAtlas
#print axioms JSPPenrose.OuterAtlas.two_end_closure_interior
