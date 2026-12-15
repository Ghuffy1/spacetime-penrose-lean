module
public import TwoEndedOuterSpherePatch
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Geometry.Manifold.MFDeriv.UniqueDifferential
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.OuterAtlas
open Filter Manifold Metric Set SmoothCoordinateChart
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem uniqueMDiffWithinAt_twoEndTruncation_of_mem_end
    (thisEnd otherEnd : SmoothCoordinateChart M) (hdis : Disjoint thisEnd.chart.source otherEnd.chart.source)
    (R T : ℝ) (hR : 0<R) {x : M} (hx : x∈thisEnd.chart.source)
    (hD : x∈twoEndTruncation thisEnd otherEnd R T) :
    UniqueMDiffWithinAt (𝓡∂ 3) (twoEndTruncation thisEnd otherEnd R T) x := by
  let D := twoEndTruncation thisEnd otherEnd R T
  have inside (p : M) (hp : p∈thisEnd.chart.source) : p∈D ↔ ‖thisEnd.chart p‖≤R := by
    have hother := Set.disjoint_left.mp hdis hp
    change ¬((p∈thisEnd.chart.source ∧ R<‖thisEnd.chart p‖) ∨
      (p∈otherEnd.chart.source ∧ T<‖otherEnd.chart p‖)) ↔ ‖thisEnd.chart p‖≤R
    simp [hp,hother]
  have ht := thisEnd.chart.map_source hx
  have hmem : thisEnd.chart x∈closedBall (0:SpatialPoint) R := by
    simpa only [mem_closedBall,dist_zero_right] using (inside x hx).mp hD
  have hball : UniqueDiffOn ℝ (closedBall (0:SpatialPoint) R) :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by rw [interior_closedBall _ hR.ne']; exact ⟨0,mem_ball_self hR⟩)
  have hu : UniqueMDiffWithinAt 𝓘(ℝ,SpatialPoint) (closedBall (0:SpatialPoint) R) (thisEnd.chart x) :=
    (hball _ hmem).uniqueMDiffWithinAt
  have hImage := (hu.inter (thisEnd.chart.open_target.mem_nhds ht)).image_denseRange
    (thisEnd.chart_differentiable.symm.mdifferentiableAt ht).hasMFDerivAt.hasMFDerivWithinAt
    (thisEnd.chart_differentiable.symm.mfderiv_surjective ht).denseRange
  have sub : thisEnd.chart.symm '' (closedBall (0:SpatialPoint) R ∩ thisEnd.chart.target) ⊆D := by
    rintro _ ⟨y,⟨hy,hyT⟩,rfl⟩
    apply (inside _ (thisEnd.chart.map_target hyT)).mpr
    simpa only [thisEnd.chart.right_inv hyT,mem_closedBall,dist_zero_right] using hy
  simpa only [thisEnd.chart.left_inv hx] using hImage.mono sub

/-- The union of the two ends and an interior core covers the closed truncation. This includes the manifold differentiability needed at both exterior faces. -/
theorem uniqueMDiffOn_twoEndTruncation
    (first second : SmoothCoordinateChart M) (hdis : Disjoint first.chart.source second.chart.source)
    (R T : ℝ) (hR : 0<R) (hT : 0<T)
    (hcore : (first.chart.source ∪ second.chart.source)ᶜ ⊆ interior (twoEndTruncation first second R T)) :
    UniqueMDiffOn (𝓡∂ 3) (twoEndTruncation first second R T) := by
  intro x hx
  by_cases h1 : x∈first.chart.source
  · exact uniqueMDiffWithinAt_twoEndTruncation_of_mem_end first second hdis R T hR h1 hx
  by_cases h2 : x∈second.chart.source
  · rw [twoEndTruncation_comm] at hx ⊢
    exact uniqueMDiffWithinAt_twoEndTruncation_of_mem_end second first hdis.symm T R hT h2 hx
  have hc := hcore (show x∈(first.chart.source ∪ second.chart.source)ᶜ from fun h => h.elim h1 h2)
  exact (isOpen_interior.uniqueMDiffWithinAt hc).mono interior_subset

end JSPPenrose.OuterAtlas
#print axioms JSPPenrose.OuterAtlas.uniqueMDiffWithinAt_twoEndTruncation_of_mem_end
#print axioms JSPPenrose.OuterAtlas.uniqueMDiffOn_twoEndTruncation
