import NormalizedCutAtlas

/-! A violating pair whose endpoint lies on an artificial patch edge can
always be represented at strictly lower cost in a second chart. -/
noncomputable section
namespace JSPPenrose.ChartComparison
open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

abbrev stretch : SpatialPoint → SpatialPoint := OpenPartialHomeomorph.univUnitBall.symm
abbrev shrink : SpatialPoint → SpatialPoint := OpenPartialHomeomorph.univUnitBall
def expandedCut (e : SmoothCoordinateChart M) (D : Set M) (r : ℝ) := stretch '' rawCut e D r
def fromExpanded (e : SmoothCoordinateChart M) (x : SpatialPoint) : M := e.chart.symm (shrink x)

omit [T2Space M] in
theorem fromExpanded_stretch (e : SmoothCoordinateChart M) {x : SpatialPoint} (hx : ‖x‖ < 1) :
    fromExpanded e (stretch x) = e.chart.symm x := by
  exact congrArg (fun u => e.chart.symm u)
    (OpenPartialHomeomorph.univUnitBall.right_inv (mem_ball_zero_iff.mpr hx))

theorem expandedCut_compact (e : SmoothCoordinateChart M) (D : Set M) (closed : IsClosed D)
    {r : ℝ} (hr : r < 1) (target : closedBall 0 1 ⊆ e.chart.target) :
    IsCompact (expandedCut e D r) := by
  apply (rawCut_compact e D closed r ((closedBall_subset_closedBall hr.le).trans target)).image_of_continuousOn
  exact OpenPartialHomeomorph.univUnitBall.continuousOn_symm.mono
    (fun x hx => mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx.1).trans_lt hr))

theorem inner_expanded_point (e : SmoothCoordinateChart M) (D : Set M) {r : ℝ}
    (hr : 1/2 < r) (p : M) (hp : p ∈ D) (core : p ∈ innerPatch e) :
    expanded e p ∈ expandedCut e D r ∧ fromExpanded e (expanded e p) = p := by
  have norm : ‖e.chart p‖ < 1/2 := mem_ball_zero_iff.mp (show e.chart p ∈ ball 0 (1/2 : ℝ) from core.2)
  have eq := e.chart.left_inv core.1
  exact ⟨⟨e.chart p,⟨mem_closedBall_zero_iff.mpr (norm.trans hr).le,by change e.chart.symm (e.chart p) ∈ D; rwa [eq]⟩,rfl⟩,
    (fromExpanded_stretch e (norm.trans (by norm_num))).trans eq⟩

theorem fromExpanded_mem (e : SmoothCoordinateChart M) {D : Set M} {r : ℝ} (hr : r < 1)
    {s : SpatialPoint} (hs : s ∈ expandedCut e D r) : fromExpanded e s ∈ D := by
  obtain ⟨x,hx,rfl⟩ := hs
  rw [fromExpanded_stretch e ((mem_closedBall_zero_iff.mp hx.1).trans_lt hr)]
  exact hx.2

theorem fromExpanded_mem_interior (e : SmoothCoordinateChart M) (D : Set M)
    {r : ℝ} (hr : r < 1) (target : closedBall 0 1 ⊆ e.chart.target)
    {s : SpatialPoint} (hs : s ∈ interior (expandedCut e D r)) : fromExpanded e s ∈ interior D := by
  have st : s ∈ (expandedChart e).chart.target := by rw [expandedChart_target e target]; trivial
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset ((expandedChart e).chart.symm.image_mem_nhds st (mem_interior_iff_mem_nhds.mp hs))
  rintro _ ⟨z,hz,rfl⟩
  exact fromExpanded_mem e hr hz

omit [T2Space M] in
theorem raw_sphere_of_artificial_edge (e : SmoothCoordinateChart M) (D : Set M)
    {r : ℝ} (hr : r < 1) (target : closedBall 0 1 ⊆ e.chart.target)
    {x : SpatialPoint} (hx : x ∈ rawCut e D r) (edge : stretch x ∉ interior (expandedCut e D r))
    (off : e.chart.symm x ∉ frontier D) : ‖x‖ = r := by
  have le := mem_closedBall_zero_iff.mp hx.1
  apply le_antisymm le
  by_contra! inside
  have phys : e.chart.symm x ∈ interior D := by
    by_contra h
    exact off ⟨subset_closure hx.2,h⟩
  have tx := target (mem_closedBall_zero_iff.mpr (le.trans hr.le))
  have n1 : closedBall 0 r ∈ 𝓝 x := mem_of_superset (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.mpr inside)) ball_subset_closedBall
  have n2 : e.chart.symm ⁻¹' D ∈ 𝓝 x :=
    (e.chart.continuousOn_symm.continuousAt (e.chart.open_target.mem_nhds tx)).preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp phys)
  apply edge
  exact mem_interior_iff_mem_nhds.mpr
    (OpenPartialHomeomorph.univUnitBall.symm.image_mem_nhds
      (mem_ball_zero_iff.mpr (le.trans_lt hr)) (inter_mem n1 n2))

theorem atlas_artificial_edge_transfer {ι : Type*} [Fintype ι] (e : ι → SmoothCoordinateChart M)
    (D : Set M) (closed : IsClosed D) (target : ∀ i, closedBall 0 1 ⊆ (e i).chart.target)
    (cover : ∀ p ∈ D, ∃ i, p ∈ innerPatch (e i)) :
    ∃ r ∈ Ioo (1/2 : ℝ) 1, ∃ d > (0:ℝ), ∀ i, ∀ s ∈ expandedCut (e i) D r,
      ∀ t ∈ expandedCut (e i) D r, 0 < dist s t → dist s t < d →
      fromExpanded (e i) s ∉ frontier D → fromExpanded (e i) t ∉ frontier D →
      (s ∉ interior (expandedCut (e i) D r) ∨ t ∉ interior (expandedCut (e i) D r)) →
      ∃ j, ∃ u ∈ expandedCut (e j) D r, ∃ v ∈ expandedCut (e j) D r,
        fromExpanded (e j) u = fromExpanded (e i) s ∧ fromExpanded (e j) v = fromExpanded (e i) t ∧
        dist u v < dist s t := by
  obtain ⟨L,d,hd,changeChart⟩ := uniform_inner_changes e D closed target cover
  obtain ⟨r,hr,gain⟩ := exists_unitBall_edge_expansion (E := SpatialPoint) (L:ℝ)
  refine ⟨r,hr,d,hd,?_⟩
  intro i s hs t ht diff near offX offY edge
  obtain ⟨x,hx,rfl⟩ := hs
  obtain ⟨y,hy,rfl⟩ := ht
  have nx := mem_closedBall_zero_iff.mp hx.1
  have ny := mem_closedBall_zero_iff.mp hy.1
  have ix := nx.trans_lt hr.2
  have iy := ny.trans_lt hr.2
  have xx := fromExpanded_stretch (e i) ix
  have yy := fromExpanded_stretch (e i) iy
  rw [xx] at offX ⊢
  rw [yy] at offY ⊢
  have hxy : x ≠ y := fun eq => (dist_pos.mp diff) (congrArg stretch eq)
  have small := (unitBall_dist_le_expanded x y ix iy).trans_lt near
  obtain ⟨j,cx,cy,comp⟩ := changeChart i x ⟨mem_closedBall_zero_iff.mpr ix.le,hx.2⟩ y small
  have ux := inner_expanded_point (e j) D hr.1 _ hx.2 cx
  have uy := inner_expanded_point (e j) D hr.1 _ hy.2 cy
  refine ⟨j,_,ux.1,_,uy.1,ux.2,uy.2,comp.trans_lt ?_⟩
  rcases edge with ex | ey
  · exact gain x y (raw_sphere_of_artificial_edge (e i) D hr.2 (target i) hx ex offX) ny hxy
  · simpa only [dist_comm y x,dist_comm (stretch y) (stretch x)] using
      gain y x (raw_sphere_of_artificial_edge (e i) D hr.2 (target i) hy ey offY) nx hxy.symm

end JSPPenrose.ChartComparison
#print axioms JSPPenrose.ChartComparison.atlas_artificial_edge_transfer
