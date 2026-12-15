import JSPPenrose.PreparedCutC1Extension
import JSPPenrose.ArtificialSphereShear

/-! At each point of either artificial boundary the cut is a coordinate
half-ball and the normal and tangential inverse metric components vanish
on the entire planar face of the chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.ChartComparison
open Set Filter MeasureTheory Metric Manifold FixedProfileJet OuterAtlas
open scoped Topology Manifold ContDiff
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

private def HasOrthogonalCutChart (data : SmoothInitialData M) (D : Set M) (p : M) : Prop :=
  ∃ e : SmoothCoordinateChart M, ∃ r > (0 : ℝ), p ∈ e.chart.source ∧ e.chart p = 0 ∧
    closedBall (0 : SpatialPoint) r ⊆ e.chart.target ∧
    (∀ x ∈ e.chart.source, (x ∈ interior D ↔ 0 < e.chart x 0) ∧ (x ∈ D ↔ 0 ≤ e.chart x 0)) ∧
    ∀ i j : SpatialIndex, ¬(i = 0 ↔ j = 0) →
      ∀ y ∈ closedBall (0 : SpatialPoint) r, y 0 = 0 → (e.metricInCoordinates data y)⁻¹ i j = 0

private theorem orthogonal_chart_on_end (data : SmoothInitialData M) (a b : SmoothCoordinateChart M)
    (disj : Disjoint a.chart.source b.chart.source) (R T : ℝ) (hR : 0<R) (p : M) (hp : p ∈ a.chart.source) :
    let D := twoEndTruncation a b R T
    p ∈ D → p ∉ interior D → HasOrthogonalCutChart data D p := by
  intro D hd notIn
  have side (y : M) (hy : y ∈ a.chart.source) : y ∈ D ↔ ‖a.chart y‖ ≤ R := by
    have other := Set.disjoint_left.mp disj hy
    change ¬((y ∈ a.chart.source ∧ R < ‖a.chart y‖) ∨ (y ∈ b.chart.source ∧ T < ‖b.chart y‖)) ↔ _
    simp [hy,other]
  have image : a.chart.IsImage D (closedBall (0 : SpatialPoint) R) :=
    fun y hy => by simpa only [mem_closedBall,dist_zero_right] using (side y hy).symm
  have ins := image.interior
  rw [interior_closedBall (0 : SpatialPoint) hR.ne'] at ins
  have inside : p ∈ interior D ↔ ‖a.chart p‖ < R := by
    simpa only [mem_ball,dist_zero_right] using (ins hp).symm
  have sphere := le_antisymm ((side p hp).mp hd) (le_of_not_gt fun h => notIn (inside.mpr h))
  obtain ⟨c,hpC,zero,_,_,_,faces,_⟩ :=
    exists_two_ended_outer_sphere_patch data a b disj R T hR (a.chart p) sphere (a.chart.map_source hp)
  rw [a.chart.left_inv hp] at hpC zero
  obtain ⟨e,hpE,same,sub,normal,mixed⟩ := c.exists_orthogonalized_chart data p hpC (by rw [zero]; rfl)
  have base : e.chart p = 0 := same.trans zero
  have ht : (0 : SpatialPoint) ∈ e.chart.target := base ▸ e.chart.map_source hpE
  obtain ⟨r,hr,ballSub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (e.chart.open_target.mem_nhds ht)
  refine ⟨e,r,hr,hpE,base,ballSub,?_,?_⟩
  · intro x hx
    have hs := sub hx
    have h := faces (c.chart x) (c.chart.map_source hs)
    rw [c.chart.left_inv hs] at h
    rw [normal x hx]
    exact ⟨h.1,h.2.1⟩
  · intro i j parity y hy zeroY
    have h := mixed y (ballSub hy) zeroY
    by_cases hi : i = 0
    · subst i
      exact h.2 j (fun hj => parity ⟨fun _ => hj, fun _ => rfl⟩)
    · have hj : j = 0 := by
        by_contra hj
        exact parity ⟨fun a => (hi a).elim, fun a => (hj a).elim⟩
      subst j
      exact h.1 i hi

theorem prepared_two_end_orthogonal_boundary_chart (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∀ p ∈ frontier D, ∃ e : SmoothCoordinateChart M, ∃ r > (0 : ℝ), p ∈ e.chart.source ∧ e.chart p = 0 ∧
      closedBall (0 : SpatialPoint) r ⊆ e.chart.target ∧
      (∀ x ∈ e.chart.source, (x ∈ interior D ↔ 0 < e.chart x 0) ∧ (x ∈ D ↔ 0 ≤ e.chart x 0)) ∧
      ∀ i j : SpatialIndex, ¬(i = 0 ↔ j = 0) →
        ∀ y ∈ closedBall (0 : SpatialPoint) r, y 0 = 0 → (e.metricInCoordinates data y)⁻¹ i j = 0 := by
  intro D p hp
  change HasOrthogonalCutChart data D p
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial
    geometry.first_exterior geometry.second_exterior
  have member := compact.isClosed.frontier_subset hp
  have notIn := hp.2
  have core := geometry.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT))
  by_cases hc : p ∈ c.chart.source
  · exact orthogonal_chart_on_end data c b geometry.disjoint R T hR p hc member notIn
  by_cases hb : p ∈ b.chart.source
  · have swap : twoEndTruncation b c T R = D := twoEndTruncation_comm b c T R
    simpa only [swap] using (orthogonal_chart_on_end data b c geometry.disjoint.symm T R hT p hb
      (swap.symm ▸ member) (by rwa [swap]))
  exact (notIn (core (show p ∈ (c.chart.source ∪ b.chart.source)ᶜ from fun h => h.elim hc hb))).elim

end JSPPenrose.ChartComparison
