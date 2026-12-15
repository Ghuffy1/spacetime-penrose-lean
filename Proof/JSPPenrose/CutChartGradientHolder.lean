import JSPPenrose.PreparedHolderFirstInterior
import JSPPenrose.ProfileChartUpperAgreement
import JSPPenrose.DirichletNormalRecovery

/-! A Hölder assumption on the input uses only its derivatives in the open cut.
On a flattened face the ambient extension has the same modulus up to the edge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace JSPPenrose.ChartComparison
open Set Filter Metric Manifold NeumannReflection
open scoped Topology Manifold ContDiff NNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

def CutChartGradientHolder (D : Set M) (Z : M → ℝ) : Prop :=
  ∀ (e : SmoothCoordinateChart M) (x : SpatialPoint) (r : ℝ), 0 < r →
    closedBall x r ⊆ e.chart.target →
    ∃ K α : ℝ≥0, 0 < α ∧ HolderOnWith K α (gradient (Z ∘ e.chart.symm))
      (ball x r ∩ e.chart.symm ⁻¹' interior D)

theorem CutChartGradientHolder.congr {D : Set M} {Z Y : M → ℝ}
    (h : CutChartGradientHolder D Z) (eq : EqOn Y Z D) : CutChartGradientHolder D Y := by
  intro e x r hr sub
  obtain ⟨K,α,hα,hold⟩ := h e x r hr sub
  have gradEq : EqOn (gradient (Y ∘ e.chart.symm)) (gradient (Z ∘ e.chart.symm))
      (ball x r ∩ e.chart.symm ⁻¹' interior D) := by
    intro y hy
    have cont : ContinuousAt e.chart.symm y := e.chart.symm.continuousAt (sub (ball_subset_closedBall hy.1))
    have same : Y ∘ e.chart.symm =ᶠ[𝓝 y] Z ∘ e.chart.symm := by
      filter_upwards [cont.preimage_mem_nhds (isOpen_interior.mem_nhds hy.2)] with w hw
      exact eq (interior_subset hw)
    unfold gradient
    rw [same.fderiv_eq]
  refine ⟨K,α,hα,?_⟩
  intro y hy z hz
  rw [gradEq hy,gradEq hz]
  exact hold y hy z hz

theorem CutChartGradientHolder.interior_gradient {D : Set M} {Z : M → ℝ}
    (h : CutChartGradientHolder D Z) (x : M) (hx : x ∈ interior D)
    (phys : (𝓡∂ 3).IsInteriorPoint x) :
    ∃ r > (0 : ℝ), ∃ K α : ℝ≥0, 0 < α ∧ HolderOnWith K α
      (gradient (Z ∘ (interiorSmoothCoordinateChart x).chart.symm))
      (closedBall ((interiorSmoothCoordinateChart x).chart x) r) := by
  let e := interiorSmoothCoordinateChart x
  have hs : x ∈ e.chart.source := mem_interiorSmoothCoordinateChart_source phys
  have ht := e.chart.map_source hs
  have near : e.chart.target ∩ e.chart.symm ⁻¹' interior D ∈ 𝓝 (e.chart x) :=
    inter_mem (e.chart.open_target.mem_nhds ht)
      ((e.chart.symm.continuousAt ht).preimage_mem_nhds
        (isOpen_interior.mem_nhds (by rwa [e.chart.left_inv hs])))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp near
  have sub' := (closedBall_subset_ball (half_lt_self hr)).trans sub
  obtain ⟨K,α,hα,hold⟩ := h e (e.chart x) (r / 2) (half_pos hr) (sub'.trans inter_subset_left)
  refine ⟨r/2/2,half_pos (half_pos hr),K,α,hα,hold.mono ?_⟩
  intro y hy
  have hball := closedBall_subset_ball (half_lt_self (half_pos hr)) hy
  exact ⟨hball,(sub' (ball_subset_closedBall hball)).2⟩

private theorem holderOnWith_of_closure_at {f : SpatialPoint → SpatialPoint} {s t : Set SpatialPoint}
    {K α : ℝ≥0} (hold : HolderOnWith K α f s) (sub : t ⊆ closure s)
    (cont : ∀ x ∈ t, ContinuousAt f x) : HolderOnWith K α f t := by
  rw [← Real.toNNReal_coe (r := K)]
  apply CompactFlatHessian.holderOnWith_of_real_distance_bound (K : ℝ) K.coe_nonneg α
  intro x hx y hy
  have hxy : (x,y) ∈ closure (s ×ˢ s) := by
    rw [closure_prod_eq]
    exact ⟨sub hx,sub hy⟩
  haveI : NeBot (𝓝[s ×ˢ s] (x,y)) := mem_closure_iff_nhdsWithin_neBot.mp hxy
  have left : ContinuousAt (fun p : SpatialPoint × SpatialPoint => dist (f p.1) (f p.2)) (x,y) :=
    ((cont x hx).comp (x := (x,y)) (f := Prod.fst) continuousAt_fst).dist
      ((cont y hy).comp (x := (x,y)) (f := Prod.snd) continuousAt_snd)
  have right : Continuous (fun p : SpatialPoint × SpatialPoint =>
      (K : ℝ) * dist p.1 p.2 ^ (α : ℝ)) :=
    continuous_const.mul ((continuous_fst.dist continuous_snd).rpow_const (fun _ => Or.inr α.coe_nonneg))
  have tl : Tendsto (fun p : SpatialPoint × SpatialPoint => dist (f p.1) (f p.2))
      (𝓝[s ×ˢ s] (x,y)) (𝓝 (dist (f x) (f y))) := left.continuousWithinAt
  have tr : Tendsto (fun p : SpatialPoint × SpatialPoint => (K : ℝ) * dist p.1 p.2 ^ (α : ℝ))
      (𝓝[s ×ˢ s] (x,y)) (𝓝 ((K : ℝ) * dist x y ^ (α : ℝ))) :=
    right.continuousAt.continuousWithinAt
  apply le_of_tendsto_of_tendsto tl tr
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact hold.dist_le hp.1 hp.2

theorem CutChartGradientHolder.upper_gradient {D : Set M} {Z : M → ℝ}
    (h : CutChartGradientHolder D Z) (smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z)
    (e : SmoothCoordinateChart M) (r a : ℝ) (hr : 0 < r) (ha : a < r)
    (target : closedBall (0 : SpatialPoint) r ⊆ e.chart.target)
    (inside : e.chart.symm '' openUpperHalfBall 0 0 r ⊆ interior D) :
    ∃ K α : ℝ≥0, 0 < α ∧ HolderOnWith K α (gradient (Z ∘ e.chart.symm))
      (closedBall (0 : SpatialPoint) a ∩ closedUpperHalfSpace (0 : SpatialIndex)) := by
  obtain ⟨K,α,hα,hold⟩ := h e 0 r hr target
  have sub : openUpperHalfBall 0 0 r ⊆ ball (0 : SpatialPoint) r ∩ e.chart.symm ⁻¹' interior D :=
    fun _ hy => ⟨hy.1,inside (mem_image_of_mem _ hy)⟩
  refine ⟨K,α,hα,holderOnWith_of_closure_at (hold.mono sub) ?_ ?_⟩
  · intro y hy
    have hhalf : y ∈ closure (upperHalfSpace (0 : SpatialIndex)) := by
      simpa only [upperHalfSpace, closedUpperHalfSpace, closure_open_halfSpace, mem_setOf_eq] using hy.2
    have hit := isOpen_ball.closure_inter ⟨hhalf,closedBall_subset_ball ha hy.1⟩
    simpa only [openUpperHalfBall, inter_comm] using hit
  · intro y hy
    have ty := target (closedBall_subset_closedBall ha.le hy.1)
    have reg := e.scalar_contDiffAt_of_contMDiffAt_one Z ty smooth.contMDiffAt
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.continuousAt.comp
      (reg.fderiv_right (m := 0) (by norm_num)).continuousAt

end JSPPenrose.ChartComparison
