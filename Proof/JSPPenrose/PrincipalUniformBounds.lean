import JSPPenrose.PrincipalStatePositive
import JSPPenrose.PrincipalStateIdentification
import JSPPenrose.StateMatrixBounds

/-! Simultaneous ellipticity and Hölder bounds on profile matrices built from a bounded family of chart states. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance PrincipalUniformBoundsMeas : MeasurableSpace M := borel M
local instance PrincipalUniformBoundsBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian
open scoped Matrix.Norms.Elementwise

omit [T2Space M] in
theorem chart_states_uniform {I : Type*} (e : SmoothCoordinateChart M) (d : SmoothInitialData M)
    (scale : ℝ) (hs : 0 < scale) {V : Set SpatialPoint}
    {p : SpatialPoint} {R H : ℝ} (hr : 0 ≤ R) (hh : 0 ≤ H)
    (ht : closedBall p R ⊆ e.chart.target)
    (state : I → SpatialPoint → SecondFluxState)
    (bound : ∀ i, ∀ x ∈ V, (state i x).1 ∈ closedBall p R ∧
      |(state i x).2.1| ≤ H ∧ ‖(state i x).2.2‖ ≤ H)
    {K α : ℝ≥0} (hold : ∀ i, HolderOnWith K α (state i) V) :
    ∃ ell > (0:ℝ), ∃ M ≥ (0:ℝ), ∃ L : ℝ≥0,
      ∀ i, ChartMatrixBounds V (fun x => (secondFluxStateMaps e d scale hs (state i x)).1)
        ell M L α := by
  let D : Set SecondFluxState := closedBall p R ×ˢ
    (closedBall (0:ℝ) H ×ˢ closedBall (0:SpatialPoint →L[ℝ] ℝ) H)
  have hc : IsCompact D := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have ne : D.Nonempty :=
    ⟨(p,0,0),mem_closedBall_self hr,mem_closedBall_self hh,mem_closedBall_self hh⟩
  have cv : Convex ℝ D := (convex_closedBall _ _).prod
    ((convex_closedBall _ _).prod (convex_closedBall _ _))
  let P := fun u => (secondFluxStateMaps e d scale hs u).1
  have smooth : ContDiffOn ℝ 1 P D :=
    fun u hu => (second_flux_state_smooth e d scale hs u (ht hu.1)).fst.contDiffWithinAt
  have pd : ∀ u ∈ D, (P u).PosDef := fun u hu => principal_state_pos e d scale hs u (ht hu.1)
  have inD (i : I) : MapsTo (state i) V D := by
    intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := bound i x hx
    exact ⟨h₁,by simpa only [mem_closedBall,dist_zero_right,Real.norm_eq_abs] using h₂,
      by simpa only [mem_closedBall,dist_zero_right] using h₃⟩
  exact compact_posdef_bounds hc ne cv P smooth pd state inD hold

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
