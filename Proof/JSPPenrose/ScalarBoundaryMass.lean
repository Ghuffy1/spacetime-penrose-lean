import JSPPenrose.CutHessianMass

/-! Hessian mass on one side of either artificial boundary. The centers may lie on the opposite side. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ScalarBoundaryMassMeas : MeasurableSpace M := borel M
local instance ScalarBoundaryMassBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open NeumannReflection ManifoldMixedGraph.ArtificialDirichlet
variable [ConnectedSpace M]

theorem scalar_boundary_mass (B : ℝ) (hb : 0 ≤ B) (p : M) (hp : p ∈ frontier A.cut) :
    ∃ e : SmoothCoordinateChart M, p ∈ e.chart.source ∧ e.chart p = 0 ∧
      (∀ x ∈ e.chart.source, x ∈ interior A.cut ↔ 0 < e.chart x 0) ∧
      ∃ a > (0:ℝ), a ≤ 1 ∧ closedBall (0 : SpatialPoint) (2*a) ⊆ e.chart.target ∧
      (∀ i j : SpatialIndex, ¬(i = 0 ↔ j = 0) → ∀ y ∈ closedBall (0 : SpatialPoint) (2*a),
        y 0 = 0 → (e.metricInCoordinates data y)⁻¹ i j = 0) ∧
      ∃ K > (0:ℝ), ∀ i : A.BoundedInput B,
        ChartMassBound (A.scalarFamily B i ∘ e.chart.symm) 0 (upperHalfSpace 0) a K := by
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
  obtain ⟨a,ha,ha8,ha1,K,hK,solve⟩ :=
    exists_homotopy_chart_hessian_growth data isOpen_interior A.compactInterior A.cut
      A.uniqueMDiff A.denseInterior.subset Subset.rfl e (fun x _ => A.geom.interior x)
      r hr target inclusion mixed closedSide inverse hinverse (fun y hy => hinv (targetSub hy))
      C hC smaller graph trace values A.n A.positive A.τ B B L (H*(L+L)) hb hb hl.le (by positivity)
  have sm : closedBall (0:SpatialPoint) (2*a) ⊆ closedBall (0:SpatialPoint) r :=
    closedBall_subset_closedBall (by linarith)
  refine ⟨e,src,center,side,a,ha,ha1,sm.trans target,
    fun i j hij y hy => mixed i j hij y (sm hy),K,hK,?_⟩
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
  obtain ⟨w,smooth,v,hold⟩ := solve s Y reg vals grad u eq h₀ coord
  have sub : openUpperHalfBall 0 (0 : SpatialPoint) (r/32) ⊆ openUpperHalfBall 0 0 (r/4) :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  have agree := A.boundary_value_agreement e side _ F.val (A.solve_spec s (A.decode Z)).continuous
    (valueMap data A.compactInterior u : M → ℝ) rep _ smooth
    (v.trans (ae_restrict_of_ae_restrict_of_subset sub (values u)))
  have hit : ball (0 : SpatialPoint) (2*a) ⊆ e.chart.target :=
    ball_subset_closedBall.trans (sm.trans target)
  have onSide (x : SpatialPoint) (hx : x ∈ ball (0:SpatialPoint) (2*a)) (hu : x ∈ upperHalfSpace 0) :
      e.chart.symm x ∈ interior A.cut :=
    inclusion (mem_image_of_mem _ (show x ∈ openUpperHalfBall 0 0 r from
      ⟨ball_subset_ball (by linarith) hx,hu⟩))
  apply A.scalar_mass_of_extension B ⟨(s,Z),hZ⟩ e 0 (upperHalfSpace 0) a K w hit onSide _
    (fun c hc => hold c (ball_subset_ball ha8 hc))
  intro x hx hu
  have he := e.chart.right_inv (hit hx)
  have he' : e.chart (e.chart.symm x) ∈ ball (0:SpatialPoint) (r/32) := by
    rw [he]; exact ball_subset_ball (by linarith) hx
  have hh : F.val (e.chart.symm x) = w (e.chart (e.chart.symm x)) :=
    agree ⟨⟨e.chart.map_target (hit hx),he'⟩,interior_subset (onSide x hx hu)⟩
  rw [he] at hh
  exact hh.symm

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
