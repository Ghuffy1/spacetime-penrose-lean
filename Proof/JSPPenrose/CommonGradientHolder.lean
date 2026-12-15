import JSPPenrose.CommonBoundedJet

/-! Transfer a family of full coordinate jets to Hölder control of the physical-side gradients in every chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance CommonGradientHolderMeas : MeasurableSpace M := borel M
local instance CommonGradientHolderBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian
variable {ι : Type*}

omit [T2Space M] in
theorem local_bounded_germs {p : M} {F : ι → M → ℝ}
    (jets : CommonBoundedJetAt A.cut F p) :
    ∃ a : SmoothCoordinateChart M, p ∈ a.chart.source ∧ ∃ r > (0:ℝ),
      ∃ V ≥ (0:ℝ), ∃ C α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧
      ∀ i : ι, ∃ w : SpatialPoint → ℝ, ContDiffOn ℝ 1 w (ball (a.chart p) r) ∧
        EqOn (F i) (w ∘ a.chart) (a.representativeNeighborhood (ball (a.chart p) r) ∩ A.cut) ∧
        (∀ x ∈ closedBall (a.chart p) (r/2), ‖_root_.gradient w x‖ ≤ V) ∧
        HolderOnWith C α (_root_.gradient w) (closedBall (a.chart p) (r/2)) := by
  obtain ⟨a,ha,t,ht,β,hβ,K,hK,D,hD,germ⟩ := jets
  let r := min 1 t
  have hr : 0 < r := lt_min zero_lt_one ht
  have r1 : r ≤ 1 := min_le_left _ _
  have rt : r ≤ t := min_le_right _ _
  let U := closedBall (a.chart p) (r/2)
  have sub : U ⊆ ball (a.chart p) t := closedBall_subset_ball (by linarith)
  let α := min β 1
  have he : 0 < α := lt_min hβ zero_lt_one
  have one : α ≤ 1 := min_le_right _ _
  have dist1 (x : SpatialPoint) (hx : x ∈ U) (z : SpatialPoint) (hz : z ∈ U) : dist x z ≤ 1 := by
    have d := dist_triangle x (a.chart p) z
    rw [dist_comm (a.chart p) z] at d
    linarith only [r1,d,mem_closedBall.mp hx,mem_closedBall.mp hz]
  refine ⟨a,ha,r,hr,D,hD.le,K.toNNReal,α.toNNReal,Real.toNNReal_pos.mpr he,
    by simpa using Real.toNNReal_mono one,?_⟩
  rintro i
  obtain ⟨w,hw,agree,hold,bound,_⟩ := germ i
  have cmp (x : SpatialPoint) (hx : x ∈ U) (z : SpatialPoint) (hz : z ∈ U) :
      dist (_root_.gradient w x) (_root_.gradient w z) ≤ K * dist x z ^ α := by
    rw [dist_eq_norm,norm_gradient_sub_eq_norm_fderiv_sub]
    exact (hold z (sub hz) x (sub hx)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg (dist1 x hx z hz) he.le (min_le_left _ _)) hK)
  refine ⟨w,hw.mono (ball_subset_ball rt),?_,?_,?_⟩
  · intro q hq
    exact agree ⟨⟨hq.1.1,by rw [mem_preimage]; exact ball_subset_ball rt hq.1.2⟩,hq.2⟩
  · intro x hx
    rw [← norm_fderiv_eq_norm_gradient]
    exact bound x (sub hx)
  · apply holderOnWith_of_real_distance_bound K hK _
    simpa only [Real.coe_toNNReal _ he.le] using cmp

theorem common_gradient_holder {Y : ι → M → ℝ}
    (jets : ∀ p ∈ A.cut, CommonBoundedJetAt A.cut Y p)
    (e : SmoothCoordinateChart M) {center : SpatialPoint} {radius : ℝ}
    (target : closedBall center radius ⊆ e.chart.target) :
    ∃ C α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ ∀ i : ι,
      HolderOnWith C α (_root_.gradient (Y i ∘ e.chart.symm))
        (ball center radius ∩ e.chart.symm ⁻¹' interior A.cut) := by
  let K := closedBall center radius ∩ e.chart.symm ⁻¹' A.cut
  let S := ball center radius ∩ e.chart.symm ⁻¹' interior A.cut
  have compact : IsCompact K := by
    have cl := (e.chart.continuousOn_symm.mono target).preimage_isClosed_of_isClosed
      isClosed_closedBall A.compact.isClosed
    exact (isCompact_closedBall center radius).of_isClosed_subset cl inter_subset_left
  have sub : S ⊆ K := fun _ h => ⟨ball_subset_closedBall h.1,interior_subset (s := A.cut) h.2⟩
  let F (i : ι) := _root_.gradient (Y i ∘ e.chart.symm)
  suffices ∃ C α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ ∀ i, True → HolderOnWith C α (F i) S by
    obtain ⟨C,α,hα,h₁,h⟩ := this
    exact ⟨C,α,hα,h₁,fun i => h i trivial⟩
  apply compact_family_holder_of_local K S compact sub (fun _ => True) F
  intro x hx
  let p := e.chart.symm x
  obtain ⟨a,ha,r,hr,V,hV,C,α,hα,one,germs⟩ := A.local_bounded_germs (jets p hx.2)
  let g := a.chart ∘ e.chart.symm
  have inv := e.inverse_smooth.contMDiffAt (e.chart.open_target.mem_nhds (target hx.1))
  have fwd := a.chart_smooth.contMDiffAt (a.chart.open_source.mem_nhds ha)
  have smooth : ContDiffAt ℝ 2 g x := (fwd.comp x inv).contDiffAt.of_le (by simp)
  let U := closedBall (g x) (r / 2)
  have smaller : U ⊆ ball (a.chart p) r := closedBall_subset_ball (half_lt_self hr)
  obtain ⟨W,nb,_,M₀,hM₀,L,bounds⟩ := smooth_pullback_gradient_holder g x smooth U
    (closedBall_mem_nhds _ (half_pos hr)) V hV C α one
  let loc := a.representativeNeighborhood (ball (a.chart p) r)
  have op : IsOpen loc := a.isOpen_representativeNeighborhood isOpen_ball
  have hit : p ∈ loc := ⟨ha,show a.chart p ∈ ball (a.chart p) r from mem_ball_self hr⟩
  let W' := W ∩ e.chart.symm ⁻¹' loc
  have nb' : W' ∈ 𝓝 x := inter_mem nb (inv.continuousAt.preimage_mem_nhds (op.mem_nhds hit))

  refine ⟨W',nb',M₀,hM₀,L,α,hα,?_⟩
  intro i _
  obtain ⟨w,hw,agree,bnd,hold⟩ := germs i
  obtain ⟨bounded,holder⟩ := bounds w
    (fun y hy => (hw.contDiffAt (isOpen_ball.mem_nhds (smaller hy))).differentiableAt one_ne_zero)
    bnd hold
  have same : EqOn (F i) (_root_.gradient (w ∘ g)) (S ∩ W') := by
    intro y hy
    have cy := e.chart.symm.continuousAt (target (sub hy.1).1)
    have eq : Y i ∘ e.chart.symm =ᶠ[𝓝 y] w ∘ g := by
      filter_upwards [cy.preimage_mem_nhds (op.mem_nhds hy.2.2),
        cy.preimage_mem_nhds (isOpen_interior.mem_nhds hy.1.2)] with z hz inside
      exact agree ⟨hz,interior_subset inside⟩
    unfold F _root_.gradient
    rw [eq.fderiv_eq]
  constructor
  · intro y hy
    rw [same hy]
    exact bounded y hy.2.1
  · intro y hy z hz
    rw [same hy,same hz]
    exact holder y hy.2.1 z hz.2.1

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
