import JSPPenrose.FrozenChartGluing
import JSPPenrose.CompactLocalFamilyHolder
import JSPPenrose.SmoothHolderPullback

/-! Local coordinate representatives on the closed cut yield the chart
regularity required of the prescription for the next capillary solve.
Nothing is imposed on the derivatives of the zero extension outside the cut. -/
noncomputable section
namespace JSPPenrose.ManifoldMixedGraph
open Filter Metric Set Manifold ChartComparison
open scoped NNReal Topology ContDiff Manifold
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem cutChartGradientHolder_of_germs (D : Set M) (closed : IsClosed D)
    (Z : M → ℝ) (germs : ∀ p ∈ D, CutHolderGerm D Z p) :
    CutChartGradientHolder D Z := by
  intro e center radius _ target
  let K := closedBall center radius ∩ e.chart.symm ⁻¹' D
  let S := ball center radius ∩ e.chart.symm ⁻¹' interior D
  have compact : IsCompact K := by
    have cl := (e.chart.continuousOn_symm.mono target).preimage_isClosed_of_isClosed
      isClosed_closedBall closed
    exact (isCompact_closedBall center radius).of_isClosed_subset cl inter_subset_left
  have sub : S ⊆ K := fun _ h => ⟨ball_subset_closedBall h.1,interior_subset (s := D) h.2⟩
  let F := gradient (Z ∘ e.chart.symm)
  suffices ∃ C α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧
      ∀ _ : Unit, True → HolderOnWith C α F S by
    obtain ⟨C,α,ha,_,bound⟩ := this
    exact ⟨C,α,ha,bound () trivial⟩
  apply compact_family_holder_of_local K S compact sub (fun _ : Unit => True) (fun _ => F)
  intro x hx
  let p := e.chart.symm x
  obtain ⟨a,ha,r,hr,w,hw,agree,C,α,hα,one,hold⟩ := germs p hx.2
  let g := a.chart ∘ e.chart.symm
  have inv := e.inverse_smooth.contMDiffAt (e.chart.open_target.mem_nhds (target hx.1))
  have fwd := a.chart_smooth.contMDiffAt (a.chart.open_source.mem_nhds ha)
  have smooth : ContDiffAt ℝ 2 g x := (fwd.comp x inv).contDiffAt.of_le (by simp)
  let U := closedBall (g x) (r / 2)
  have smaller : U ⊆ ball (a.chart p) r := closedBall_subset_ball (half_lt_self hr)
  have cont : ContinuousOn (fderiv ℝ w) U :=
    (hw.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono smaller
  obtain ⟨V,bnd⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn cont
  have hV : 0 ≤ V := (norm_nonneg _).trans (bnd _ (mem_closedBall_self (half_pos hr).le))
  obtain ⟨W,nb,_,B,hB,L,bounds⟩ := smooth_pullback_gradient_holder g x smooth U
    (closedBall_mem_nhds _ (half_pos hr)) V hV C α one
  obtain ⟨bounded,holder⟩ := bounds w
    (fun y hy => (hw.contDiffAt (isOpen_ball.mem_nhds (smaller hy))).differentiableAt one_ne_zero)
    (fun y hy => by rw [gradient,LinearIsometryEquiv.norm_map]; exact bnd y hy) (hold.mono smaller)
  let A := a.representativeNeighborhood (ball (a.chart p) r)
  have op : IsOpen A := a.isOpen_representativeNeighborhood isOpen_ball
  have hit : p ∈ A := ⟨ha,show a.chart p ∈ ball (a.chart p) r from mem_ball_self hr⟩
  let W' := W ∩ e.chart.symm ⁻¹' A
  have nb' : W' ∈ 𝓝 x := inter_mem nb (inv.continuousAt.preimage_mem_nhds (op.mem_nhds hit))
  have same : EqOn F (gradient (w ∘ g)) (S ∩ W') := by
    intro y hy
    have cy := e.chart.symm.continuousAt (target (sub hy.1).1)
    have eq : Z ∘ e.chart.symm =ᶠ[𝓝 y] w ∘ g := by
      filter_upwards [cy.preimage_mem_nhds (op.mem_nhds hy.2.2),
        cy.preimage_mem_nhds (isOpen_interior.mem_nhds hy.1.2)] with z hz inside
      exact agree ⟨hz,interior_subset inside⟩
    unfold F gradient
    rw [eq.fderiv_eq]
  refine ⟨W',nb',B,hB,L,α,hα,fun _ _ => ⟨?_,?_⟩⟩
  · intro y hy
    rw [same hy]
    exact bounded y hy.2.1
  · intro y hy z hz
    rw [same hy,same hz]
    exact holder y hy.2.1 z hz.2.1

end JSPPenrose.ManifoldMixedGraph
