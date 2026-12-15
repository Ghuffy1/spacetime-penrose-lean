import JSPPenrose.ExhaustionScaledValue
import JSPPenrose.ExhaustionAffineBackground
import JSPPenrose.EndAffineInterpolation

/-! Affine approximation at variable scale for every sufficiently far interior point of every sufficiently large cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


theorem end_affine (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∃ C ≥ (0:ℝ), ∃ σ ∈ Ioc (0:ℝ) (1/6),
      ∃ r > (0:ℝ), ∃ L : ℝ,
      ∀ u : P.Solution, L ≤ u.r → ∀ x : SpatialPoint, r < ‖x‖ → ‖x‖ < u.r →
      let s := patch σ u.r x
      let f := u.F ∘ e.chart.symm
      ∀ y ∈ closedBall x (s/2), DifferentiableAt ℝ f y ∧
        hasAffineValueBounds f y s (C/s^α) α := by
  obtain ⟨A,h,hh,L,bg⟩ := P.exterior_trace_bounds e he
  obtain ⟨α,hα,hα',a,ha,t,ht,C,hC,values⟩ := relative_interior_affine_values (M:=M)
    P.n (-P.ε) A 2 2 (1/2) 2 h P.positive (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh
  obtain ⟨r,hr,out⟩ := bg a ha
  let σ := min t (1/6)
  have hσ : 0 < σ := lt_min ht (by norm_num)
  have hs' : σ ≤ 1/6 := min_le_right _ _
  refine ⟨α,⟨hα,hα'⟩,C,hC,σ,⟨hσ,hs'⟩,r+1,by positivity,L,?_⟩
  intro u hu x hx hxr s f y hy
  have hs : 0 < s := patch_pos hσ hxr
  have hst : s ≤ t := (show s ≤ σ from min_le_left _ _).trans (min_le_left _ _)
  let U := ball x (2*s)
  have bg' (z : SpatialPoint) (hz : z ∈ U) := by
    have inx := patch_inside hs' hxr (ball_subset_closedBall hz)
    exact out z (by linarith only [hx,inx.1]) u hu inx.2
  have htarg : U ⊆ e.chart.target := fun _ hz => (bg' _ hz).1
  have hyU : closedBall y s ⊆ U := by
    intro z hz
    apply mem_ball.mpr
    linarith only [dist_triangle z y x,mem_closedBall.mp hy,mem_closedBall.mp hz,hs]
  have inU := hyU (mem_closedBall_self hs.le)
  have hdom := fun z (hz : z ∈ U) => (bg' z hz).2.1
  have hF := fun z (hz : z ∈ U) => (bg' z hz).2.2.1
  have hZ : ContDiffOn ℝ 1 (u.Z ∘ e.chart.symm) U :=
    fun z hz => (bg' z hz).2.2.2.1.contDiffWithinAt
  have hint : ∀ p ∈ e.chart.source, (𝓡∂ 3).IsInteriorPoint p := fun p _ => P.geom.interior p
  refine ⟨((P.first_trace u e y (htarg inU) (hdom y inU)).1.differentiableAt (by norm_num)),?_⟩
  exact values s hs hst e data (P.cut u.r) u.F u.Z 1 P.τ U y hint isOpen_ball
    htarg hyU hdom hF hZ (le_of_eq abs_one) (P.first_trace u)
    (fun z hz => (bg' z (hyU hz)).2.2.2.2)

end JSPPenrose.FixedProfileJet.ExhaustionData
