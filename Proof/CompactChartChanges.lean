import JSPPenrose.GlobalInitialData
import RadialChartEdge
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic

/-! On a compact truncation, one Lipschitz constant and one positive radius
work for changing any sufficiently close pair to an inner coordinate chart. -/
noncomputable section
namespace JSPPenrose.ChartComparison
open Set Metric Filter Manifold
open scoped Topology ContDiff Manifold NNReal

theorem compact_chart_choices {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set E) (compact : IsCompact S) (U : ι → Set E) (openU : ∀ i, IsOpen (U i))
    (g : ι → E → F) (options : ∀ x ∈ S, ∃ i, x ∈ U i ∧ ContDiffAt ℝ 1 (g i) x) :
    ∃ L : ℝ≥0, ∃ d > (0:ℝ), ∀ x ∈ S, ∀ y, dist x y < d →
      ∃ i, x ∈ U i ∧ y ∈ U i ∧ dist (g i x) (g i y) ≤ L*dist x y := by
  classical
  have around (x : S) : ∃ i, ∃ k : ℝ≥0, ∃ V : Set E, IsOpen V ∧ x.val ∈ V ∧
      V ⊆ U i ∧ LipschitzOnWith k (g i) V := by
    obtain ⟨i,hi,reg⟩ := options x x.2
    obtain ⟨k,W,hW,lip⟩ := reg.exists_lipschitzOnWith
    refine ⟨i,k,interior W ∩ U i,isOpen_interior.inter (openU i),⟨mem_interior_iff_mem_nhds.mpr hW,hi⟩,
      inter_subset_right,lip.mono (inter_subset_left.trans interior_subset)⟩
  choose j k V openV center inU lip using around
  obtain ⟨t,cover⟩ := compact.elim_finite_subcover V openV (by
    intro x hx; exact mem_iUnion.mpr ⟨⟨x,hx⟩,center ⟨x,hx⟩⟩)
  have cover' : S ⊆ ⋃ h : (t : Set S), V h.val := by
    intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp (cover hx)
    obtain ⟨mem,hit⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨⟨z,mem⟩,hit⟩
  obtain ⟨d,hd,pick⟩ := lebesgue_number_lemma_of_metric compact (fun (h : (t : Set S)) => openV h.val) cover'
  refine ⟨∑ z ∈ t, k z,d,hd,?_⟩
  intro x hx y near
  obtain ⟨h,hit⟩ := pick x hx
  have xx := hit (mem_ball_self hd)
  have yy := hit (mem_ball.mpr ((dist_comm y x).trans_lt near))
  have larger : k h.val ≤ ∑ z ∈ t, k z := Finset.single_le_sum (fun _ _ => zero_le) h.property
  exact ⟨j h.val,inU _ xx,inU _ yy,((lip _).dist_le_mul x xx y yy).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast larger) dist_nonneg)⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

def innerPatch (e : SmoothCoordinateChart M) : Set M :=
  e.chart.source ∩ e.chart ⁻¹' ball 0 (1/2 : ℝ)

def expanded (e : SmoothCoordinateChart M) (p : M) : SpatialPoint :=
  OpenPartialHomeomorph.univUnitBall.symm (e.chart p)

def rawCut (e : SmoothCoordinateChart M) (D : Set M) (r : ℝ) : Set SpatialPoint :=
  closedBall 0 r ∩ e.chart.symm ⁻¹' D

omit [T2Space M] in
theorem rawCut_compact (e : SmoothCoordinateChart M) (D : Set M) (closed : IsClosed D)
    (r : ℝ) (target : closedBall 0 r ⊆ e.chart.target) : IsCompact (rawCut e D r) := by
  have cl := (e.chart.continuousOn_symm.mono target).preimage_isClosed_of_isClosed isClosed_closedBall closed
  exact (isCompact_closedBall (0 : SpatialPoint) r).of_isClosed_subset cl inter_subset_left

/-- All transition constants are obtained on the original unit balls before
the outer radius for the expanded charts is chosen. -/
theorem uniform_inner_changes {ι : Type*} [Fintype ι] (e : ι → SmoothCoordinateChart M)
    (D : Set M) (closed : IsClosed D) (target : ∀ i, closedBall 0 1 ⊆ (e i).chart.target)
    (cover : ∀ p ∈ D, ∃ i, p ∈ innerPatch (e i)) :
    ∃ L : ℝ≥0, ∃ d > (0:ℝ), ∀ i, ∀ x ∈ rawCut (e i) D 1, ∀ y, dist x y < d →
      ∃ j, (e i).chart.symm x ∈ innerPatch (e j) ∧ (e i).chart.symm y ∈ innerPatch (e j) ∧
        dist (expanded (e j) ((e i).chart.symm x)) (expanded (e j) ((e i).chart.symm y)) ≤ L*dist x y := by
  classical
  let U (i j : ι) := (e i).chart.target ∩ (e i).chart.symm ⁻¹' innerPatch (e j)
  let g (i j : ι) (x : SpatialPoint) := expanded (e j) ((e i).chart.symm x)
  have openU (i j : ι) : IsOpen (U i j) := (e i).chart.isOpen_inter_preimage_symm
    ((e j).chart.isOpen_inter_preimage isOpen_ball)
  have options (i : ι) (x : SpatialPoint) (hx : x ∈ rawCut (e i) D 1) :
      ∃ j, x ∈ U i j ∧ ContDiffAt ℝ 1 (g i j) x := by
    have tx := target i hx.1
    obtain ⟨j,hj⟩ := cover _ hx.2
    have inv := (e i).inverse_smooth.contMDiffAt ((e i).chart.open_target.mem_nhds tx)
    have fwd := (e j).chart_smooth.contMDiffAt ((e j).chart.open_source.mem_nhds hj.1)
    have trans := (fwd.comp x inv).contDiffAt
    have inside : (e j).chart ((e i).chart.symm x) ∈ ball (0:SpatialPoint) 1 :=
      ball_subset_ball (by norm_num : (1/2:ℝ) ≤ 1) hj.2
    have stretch : ContDiffAt ℝ 1 (OpenPartialHomeomorph.univUnitBall.symm : SpatialPoint → SpatialPoint)
        ((e j).chart ((e i).chart.symm x)) :=
      OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt (isOpen_ball.mem_nhds inside)
    exact ⟨j,⟨tx,hj⟩,stretch.comp x (trans.of_le (by simp))⟩
  choose C d hd comparison using (fun i => compact_chart_choices (rawCut (e i) D 1)
    (rawCut_compact (e i) D closed 1 (target i)) (U i) (openU i) (g i) (options i))
  by_cases empty : IsEmpty ι
  · exact ⟨0,1,zero_lt_one,fun i => (empty.false i).elim⟩
  · letI : Nonempty ι := not_isEmpty_iff.mp empty
    let all := (Finset.univ : Finset ι)
    have ne : all.Nonempty := Finset.univ_nonempty
    let small := all.inf' ne d
    have pos : 0 < small := (Finset.lt_inf'_iff _).mpr (fun i _ => hd i)
    refine ⟨∑ i, C i,small,pos,?_⟩
    intro i x hx y near
    have ds : small ≤ d i := Finset.inf'_le _ (Finset.mem_univ i)
    obtain ⟨j,hxj,hyj,hbound⟩ := comparison i x hx y (near.trans_le ds)
    have larger : C i ≤ ∑ a, C a := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)
    exact ⟨j,hxj.2,hyj.2,hbound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast larger) dist_nonneg)⟩

end JSPPenrose.ChartComparison
#print axioms JSPPenrose.ChartComparison.uniform_inner_changes
