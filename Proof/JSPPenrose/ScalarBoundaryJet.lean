import JSPPenrose.PartialHolderDerivative
import JSPPenrose.CommonCutJet
import JSPPenrose.HomotopyChartHolder

/-! A common C¹ extension radius and Hölder bound through either boundary sphere. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ScalarBoundaryJetMeas : MeasurableSpace M := borel M
local instance ScalarBoundaryJetBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open NeumannReflection ManifoldMixedGraph.ArtificialDirichlet
variable [ConnectedSpace M]

theorem scalar_boundary_jet (B : ℝ) (hb : 0 ≤ B) (p : M) (hp : p ∈ frontier A.cut) :
    CommonJetAt A.cut (A.scalarFamily B) p := by
  let : SecondCountableTopology M := second_countable_of_two_end_cut A.c A.b A.R A.T A.compact
  obtain ⟨L,hl,bd⟩ := A.scalar_uniform_C1 B hb
  obtain ⟨e,r,hr,src,center,target,side,inclusion,mixed,inverse,hinverse,hinv,C,hC,dom,
      graph,trace,values,H,hH,bound⟩ := prepared_two_end_boundary_graph data data
    A.c A.b A.r₁ A.r₂ A.rate A.geom A.R A.T A.hR A.hT A.largeR A.largeT A.compactInterior p hp
  have targetSub : openUpperHalfBall 0 0 r ⊆ closedBall (0 : SpatialPoint) r :=
    inter_subset_left.trans ball_subset_closedBall
  have smaller := (Measure.map_mono (Measure.restrict_mono_set volume targetSub) hinverse).trans dom
  have closedSide : e.chart.symm '' (closedBall (0 : SpatialPoint) r ∩ closedUpperHalfSpace 0) ⊆ A.cut := by
    rintro _ ⟨x,hx,rfl⟩
    have hit := target hx.1
    have test := sphere_chart_closure_iff e (interior A.cut) side (e.chart.map_target hit)
    rw [A.denseInterior,e.chart.right_inv hit] at test
    exact test.mpr hx.2
  obtain ⟨matrix,density,_,_,_,_,_,_,_,_,_,_,_,_,_,_,α,hα,K,hK,solve⟩ :=
    exists_homotopy_chart_holder_family data isOpen_interior A.compactInterior A.cut
      A.uniqueMDiff A.denseInterior.subset Subset.rfl e (fun x _ => A.geom.interior x)
      r hr target inclusion mixed closedSide inverse hinverse (fun y hy => hinv (targetSub hy))
      C hC smaller graph trace values A.n A.positive A.τ B B L (H*(L+L)) hb hb hl.le (by positivity)
  refine ⟨e,src,r/128,by positivity,α,hα,3*K,by positivity,?_⟩
  rw [center]
  rintro ⟨⟨s,Z⟩,hZ⟩
  let F := A.scalar s Z
  obtain ⟨Y,reg,_,vals,grad,u,rep,eq,h₀,_⟩ := A.scalar_weak_path hb hl.le s Z hZ (bd s Z hZ)
  have lim := (F.norm_le_iff hl.le).mp (bd s Z hZ)
  have regular : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 F.val (interior A.cut) := F.regular.mono interior_subset
  have slope (x : M) (hx : x ∈ interior A.cut) : data.tangentNorm x (data.gradient F.val x) ≤ L := by
    rw [← data.gradientWithin_eq_gradient_of_mem_interior A.cut _ hx]
    exact (lim x (interior_subset hx)).2
  have coord := bound u F.val regular rep L L hl.le hl.le
    (fun x hx => (lim x (interior_subset hx)).1) slope
  obtain ⟨_,_,_,_,_,_,sol⟩ := solve s Y reg vals grad
  obtain ⟨w,_,_,v,_,hold⟩ := sol u eq h₀ coord
  have smooth : ContDiffOn ℝ 1 w.representative (ball 0 (r/128)) :=
    w.representative_C1.mono (ball_subset_ball (by linarith))
  refine ⟨w.representative,smooth,?_,fderiv_holder_bound_of_partialD_bound _ _ _ _ hold⟩
  have hit : openUpperHalfBall 0 (0 : SpatialPoint) (r/128) ⊆ openUpperHalfBall 0 0 (r/32) :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  have sub : openUpperHalfBall 0 (0 : SpatialPoint) (r/32) ⊆ openUpperHalfBall 0 0 (r/4) :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  exact A.boundary_value_agreement e side _ F.val (A.solve_spec s (A.decode Z)).continuous
    (valueMap data A.compactInterior u : M → ℝ) rep _ smooth (ae_restrict_of_ae_restrict_of_subset hit
      (v.trans (ae_restrict_of_ae_restrict_of_subset sub (values u))))

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
