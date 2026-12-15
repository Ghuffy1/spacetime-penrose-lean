import JSPPenrose.BoundedScalarGerms
import JSPPenrose.CompactLocalFamilyHolder

/-! The first solutions have a common gradient estimate in every fixed chart on the physical side of the cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ScalarGradientHolderMeas : MeasurableSpace M := borel M
local instance ScalarGradientHolderBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

variable [ConnectedSpace M]

theorem scalar_gradient_holder (B : ℝ) (hb : 0 ≤ B) (e : SmoothCoordinateChart M)
    {center : SpatialPoint} {radius : ℝ} (target : closedBall center radius ⊆ e.chart.target) :
    ∃ C α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ ∀ s : ℝ, ∀ Z : A.Input, ‖Z‖ ≤ B →
      HolderOnWith C α (_root_.gradient ((A.scalar s Z).val ∘ e.chart.symm))
        (ball center radius ∩ e.chart.symm ⁻¹' interior A.cut) := by
  let K := closedBall center radius ∩ e.chart.symm ⁻¹' A.cut
  let S := ball center radius ∩ e.chart.symm ⁻¹' interior A.cut
  have compact : IsCompact K := by
    have cl := (e.chart.continuousOn_symm.mono target).preimage_isClosed_of_isClosed
      isClosed_closedBall A.compact.isClosed
    exact (isCompact_closedBall center radius).of_isClosed_subset cl inter_subset_left
  have sub : S ⊆ K := fun _ h => ⟨ball_subset_closedBall h.1,interior_subset (s := A.cut) h.2⟩
  let F (i : A.BoundedInput B) := _root_.gradient (A.scalarFamily B i ∘ e.chart.symm)
  suffices ∃ C α : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ ∀ i, True → HolderOnWith C α (F i) S by
    obtain ⟨C,α,hα,h₁,h⟩ := this
    exact ⟨C,α,hα,h₁,fun s Z hZ => h ⟨(s,Z),hZ⟩ trivial⟩
  apply compact_family_holder_of_local K S compact sub (fun _ => True) F
  intro x hx
  let p := e.chart.symm x
  obtain ⟨a,ha,r,hr,V,hV,C,α,hα,one,germs⟩ := A.bounded_scalar_germs B hb p hx.2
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
    have eq : A.scalarFamily B i ∘ e.chart.symm =ᶠ[𝓝 y] w ∘ g := by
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
