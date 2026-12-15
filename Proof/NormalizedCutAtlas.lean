import CompactChartChanges
import JSPPenrose.InteriorEllipticChart

/-! Finite smooth coordinate covers of a compact subset of the manifold
interior, with a full unit ball in every coordinate target. -/
noncomputable section
namespace JSPPenrose.ChartComparison
open Filter Manifold Set Metric
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

def postChart (e : SmoothCoordinateChart M) (f : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (forward : ContDiffOn ℝ ∞ f f.source) (backward : ContDiffOn ℝ ∞ f.symm f.target) :
    SmoothCoordinateChart M where
  chart := e.chart.trans f
  chart_smooth := by
    intro p hp
    have h := forward.contDiffAt (f.open_source.mem_nhds hp.2)
    exact (h.contMDiffAt.comp p (e.chart_smooth.contMDiffAt (e.chart.open_source.mem_nhds hp.1))).contMDiffWithinAt
  inverse_smooth := by
    intro x hx
    have h := backward.contDiffAt (f.open_target.mem_nhds hx.1)
    exact ((e.inverse_smooth.contMDiffAt (e.chart.open_target.mem_nhds hx.2)).comp x h.contMDiffAt).contMDiffWithinAt

def expandedChart (e : SmoothCoordinateChart M) : SmoothCoordinateChart M :=
  postChart e OpenPartialHomeomorph.univUnitBall.symm
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm OpenPartialHomeomorph.contDiff_univUnitBall.contDiffOn

omit [T2Space M] in
theorem expandedChart_target (e : SmoothCoordinateChart M) (target : closedBall 0 1 ⊆ e.chart.target) :
    (expandedChart e).chart.target = univ := by
  apply eq_univ_of_forall
  intro x
  have hx : x ∈ (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph SpatialPoint SpatialPoint).source := trivial
  exact ⟨hx,target (ball_subset_closedBall (OpenPartialHomeomorph.univUnitBall.map_source hx))⟩

omit [T2Space M] in
theorem normalized_chart_at (p : M) (interior : (𝓡∂ 3).IsInteriorPoint p) :
    ∃ e : SmoothCoordinateChart M, e.chart.target = univ ∧ p ∈ innerPatch e := by
  let o := interiorSmoothCoordinateChart p
  have src : p ∈ o.chart.source := mem_interiorSmoothCoordinateChart_source interior
  let c := o.chart p
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp o.chart.open_target c (o.chart.map_source src)
  let f : OpenPartialHomeomorph SpatialPoint SpatialPoint := OpenPartialHomeomorph.univBall c r
  have sf : f.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have tf : f.target = ball c r := OpenPartialHomeomorph.univBall_target _ hr
  have fs : ContDiffOn ℝ ∞ f.symm f.target := by
    rw [tf]; exact OpenPartialHomeomorph.contDiffOn_univBall_symm
  let e := postChart o f.symm fs OpenPartialHomeomorph.contDiff_univBall.contDiffOn
  have all : e.chart.target = univ := by
    apply eq_univ_of_forall
    intro x
    have mem : x ∈ f.source := by rw [sf]; trivial
    exact ⟨mem,sub (tf ▸ f.map_source mem)⟩
  have center : e.chart p = 0 := OpenPartialHomeomorph.univBall_symm_apply_center c r
  refine ⟨e,all,⟨⟨src,?_⟩,?_⟩⟩
  · change c ∈ f.target
    rw [tf]; exact mem_ball_self hr
  · change e.chart p ∈ ball 0 (1/2 : ℝ)
    rw [center]; exact mem_ball_self (by norm_num)

theorem exists_normalized_cut_atlas (D : Set M) (compact : IsCompact D)
    (interior : ∀ p ∈ D, (𝓡∂ 3).IsInteriorPoint p) :
    ∃ (t : Finset D) (e : t → SmoothCoordinateChart M),
      (∀ i, (e i).chart.target = univ) ∧ ∀ p ∈ D, ∃ i, p ∈ innerPatch (e i) := by
  classical
  choose chart target center using (fun p : D => normalized_chart_at p.val (interior p p.property))
  let U (p : D) := innerPatch (chart p)
  obtain ⟨t,cover⟩ := compact.elim_finite_subcover U
    (fun p => (chart p).chart.isOpen_inter_preimage isOpen_ball) (by
      intro p hp; exact mem_iUnion.mpr ⟨⟨p,hp⟩,center ⟨p,hp⟩⟩)
  refine ⟨t,fun i => chart i.val,fun i => target i.val,?_⟩
  intro p hp
  obtain ⟨a,ha⟩ := mem_iUnion.mp (cover hp)
  obtain ⟨member,hit⟩ := mem_iUnion.mp ha
  exact ⟨⟨a,member⟩,hit⟩

end JSPPenrose.ChartComparison
#print axioms JSPPenrose.ChartComparison.exists_normalized_cut_atlas
