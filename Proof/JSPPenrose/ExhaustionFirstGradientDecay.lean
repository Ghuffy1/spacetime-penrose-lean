import JSPPenrose.ExhaustionAffineEnds
import JSPPenrose.ExhaustionFluxTest

/-! Exponential decay of first derivatives up to moving end spheres from the scaled affine and value estimates. -/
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

open EndBarrier

theorem cut_gradient_decay (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) :
    ∃ C > (0:ℝ), ∃ d > (0:ℝ), ∃ r > (0:ℝ), ∃ L : ℝ,
      ∀ u : P.Solution, L ≤ u.r → ∀ x : SpatialPoint, r < ‖x‖ → ‖x‖ < u.r →
      ‖fderiv ℝ (u.F ∘ e.chart.symm) x‖ ≤ C * Real.exp (-(d*‖x‖)) := by
  obtain ⟨α,⟨hα,hα'⟩,C,hC,σ,⟨hs,hs'⟩,r,hr,L,aff⟩ := P.end_affine e he
  obtain ⟨A,hA,d,hd,r',hr',L',val⟩ := P.scaled_values e he hs hs'
  refine ⟨4*A+affineCost C α,add_pos_of_pos_of_nonneg (by positivity) (cost_nonneg hC hα),
    α*d/2,by positivity,max r r',lt_max_of_lt_left hr,max L L',?_⟩
  intro u hu x hx hxr
  obtain ⟨a,b⟩ := max_le_iff.mp hu
  obtain ⟨c,g⟩ := max_lt_iff.mp hx
  let t := Real.exp (-(d*‖x‖/2))
  have hte : t^2 = Real.exp (-(d*‖x‖)) := by
    unfold t
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hta : t^α = Real.exp (-(α*d/2*‖x‖)) := by
    unfold t
    rw [← Real.exp_mul]
    congr 1
    ring
  have ht : t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [← hta]
  apply affine_interpolation hα hα' hC hA.le (patch_pos hs hxr) (Real.exp_pos _) ht
  intro y hy
  obtain ⟨h₁,h₂⟩ := aff u a x c hxr y hy
  refine ⟨h₁,h₂,?_⟩
  rw [hte]
  exact val u b x g hxr y hy

variable {P}

theorem LocalLimit.end_gradient_decay (G : P.LocalLimit) (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) :
    ∃ C > (0:ℝ), ∃ d > (0:ℝ), ∃ r > (0:ℝ), ∀ x : SpatialPoint, r < ‖x‖ →
      ‖fderiv ℝ (G.F ∘ e.chart.symm) x‖ ≤ C * Real.exp (-(d*‖x‖)) := by
  obtain ⟨C,hC,d,hd,r,hr,L,bd⟩ := P.cut_gradient_decay e he
  obtain ⟨s,_,reg⟩ := P.exterior_region e he
  refine ⟨C,hC,d,hd,max r s,lt_max_of_lt_left hr,?_⟩
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := max_lt_iff.mp hx
  let p := e.chart.symm x
  obtain ⟨c,_,h0,_,src,zero,hg,_⟩ := exists_slope_aligned_normal_chart data
    (fun _ : M => (0:ℝ)) p (P.geom.interior p) mdifferentiableAt_const
  obtain ⟨R,hR,_,hf,_⟩ := G.normal_jets c h0 hg
  have hit : c.chart (e.chart.symm x) ∈ ball 0 R := by
    rw [show c.chart (e.chart.symm x) = 0 from zero]
    exact mem_ball_self hR
  have a := JetConvergence.transition e c hf (reg x hx₂).1 src hit
    (show Tendsto (fun i : ℕ => i) atTop atTop from tendsto_id)
    (show Tendsto (fun _ : ℕ => x) atTop (𝓝 x) from tendsto_const_nhds)
  apply le_of_tendsto a.2.norm
  filter_upwards [G.escape.eventually (eventually_ge_atTop L),G.escape.eventually_gt_atTop ‖x‖]
    with i hi hi'
  exact bd (G.u i) hi x hx₁ hi'

end JSPPenrose.FixedProfileJet.ExhaustionData
