import JSPPenrose.ExhaustionFirstGradientDecay
import JSPPenrose.ExhaustionSlopeMetric

/-! The physical slope estimate extends continuously to the moving spheres on both ends. -/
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

theorem end_cut_slope (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) :
    ∃ C > (0:ℝ), ∃ d > (0:ℝ), ∃ r > (0:ℝ), ∃ L : ℝ,
      ∀ u : P.Solution, L ≤ u.r → ∀ x : SpatialPoint, r < ‖x‖ → ‖x‖ ≤ u.r →
      data.tangentNorm (e.chart.symm x) (data.gradientWithin (P.cut u.r) u.F (e.chart.symm x)) ≤
        C * Real.exp (-(d*‖x‖)) := by
  obtain ⟨C,hC,d,hd,r,hr,L,bd⟩ := P.cut_gradient_decay e he
  obtain ⟨s,_,reg⟩ := P.physical_slope_far e he
  refine ⟨2*C,by positivity,d,hd,max r s,lt_max_of_lt_left hr,max L (max P.r₁ P.r₂),?_⟩
  intro u hu x hx hxr
  obtain ⟨hl,hu'⟩ := max_le_iff.mp hu
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hu'
  have hR := (hr.trans (max_lt_iff.mp hx).1).trans_le hxr
  have core := P.geom.core.trans (interior_mono (twoEndTruncation_mono P.c P.b h₁ h₂))
  have unique := uniqueMDiffOn_twoEndTruncation P.c P.b P.geom.disjoint u.r u.r hR hR core
  have hf : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 u.F (P.cut u.r) :=
    u.equations.first_regular.of_le (by norm_num)
  let g := fun p => data.tangentNorm p (data.gradientWithin (P.cut u.r) u.F p)
  have hcont : ContinuousOn g (P.cut u.r) := data.gradientWithin_norm_continuousOn unique hf
  have ht := (reg x (max_lt_iff.mp hx).2).1
  have inside : e.chart.symm x ∈ P.cut u.r := by
    apply (P.cut_end_image e he u.r (e.chart.map_target ht)).mp
    simpa only [e.chart.right_inv ht,mem_closedBall,dist_zero_right] using hxr
  let l := 𝓝[ball (0:SpatialPoint) u.r] x
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_ball 0 hR.ne',mem_closedBall,dist_zero_right]
    exact hxr)
  have far : ∀ᶠ y in l, max r s < ‖y‖ ∧ ‖y‖ < u.r := by
    refine (eventually_nhdsWithin_of_eventually_nhds
      ((continuous_norm.tendsto x).eventually (Ioi_mem_nhds hx))).and ?_
    exact mem_of_superset self_mem_nhdsWithin fun y hy => by
      simpa only [mem_ofPred_eq,mem_ball,dist_zero_right] using hy
  have a : Tendsto e.chart.symm l (𝓝[P.cut u.r] (e.chart.symm x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(e.chart.continuousAt_symm ht).continuousWithinAt,?_⟩
    filter_upwards [far] with y hy
    exact interior_subset ((P.cut_end_inside e he hR (reg y (max_lt_iff.mp hy.1).2).1).mpr hy.2)
  have b : Tendsto (fun y => 2*C*Real.exp (-(d*‖y‖))) l (𝓝 (2*C*Real.exp (-(d*‖x‖)))) :=
    (show Continuous (fun y : SpatialPoint => 2*C*Real.exp (-(d*‖y‖))) by fun_prop).continuousAt.continuousWithinAt
  apply le_of_tendsto_of_tendsto ((hcont _ inside).tendsto.comp a) b
  filter_upwards [far] with y hy
  obtain ⟨hy₁,hy₂⟩ := max_lt_iff.mp hy.1
  obtain ⟨hy',ineq⟩ := reg y hy₂
  have h := (P.cut_end_inside e he hR hy').mpr hy.2
  have md := ((hf _ (interior_subset h)).contMDiffAt (mem_interior_iff_mem_nhds.mp h)).mdifferentiableAt
    one_ne_zero
  change data.tangentNorm _ (data.gradientWithin _ _ _) ≤ 2*C*Real.exp (-(d*‖y‖))
  rw [data.gradientWithin_eq_gradient_of_mem_interior _ _ h,mul_assoc]
  exact (ineq u.F md).trans (mul_le_mul_of_nonneg_left (bd u hl y hy₁ hy.2) (by norm_num))

variable {P}

theorem LocalLimit.end_slope (G : P.LocalLimit) (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) :
    ∃ C > (0:ℝ), ∃ d > (0:ℝ), ∃ r > (0:ℝ), ∀ x : SpatialPoint, r < ‖x‖ →
      data.tangentNorm (e.chart.symm x) (data.gradient G.F (e.chart.symm x)) ≤
        C * Real.exp (-(d*‖x‖)) := by
  obtain ⟨C,hC,d,hd,r,hr,L,bd⟩ := P.end_cut_slope e he
  refine ⟨C,hC,d,hd,r,hr,?_⟩
  intro x hx
  let p := e.chart.symm x
  apply le_of_tendsto (G.intrinsic_jets p).2.2.2.2.1
  filter_upwards [G.escape.eventually (eventually_ge_atTop L),G.escape.eventually_gt_atTop ‖x‖,
    G.inside (isCompact_singleton (x := p))] with i hi hi' hin
  have h := bd (G.u i) hi x hx hi'.le
  rwa [data.gradientWithin_eq_gradient_of_mem_interior _ _ (hin (mem_singleton p))] at h

end JSPPenrose.FixedProfileJet.ExhaustionData
