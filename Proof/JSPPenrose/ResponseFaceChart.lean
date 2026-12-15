import JSPPenrose.ResponseTrace

/-! One boundary chart for both equations, with source growth for the first and an identified Dirichlet trace operator for the second. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseFaceChartMeas : MeasurableSpace M := borel M
local instance ResponseFaceChartBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open NeumannReflection ManifoldMixedGraph.ArtificialDirichlet EllipticPdes.Embedding
variable [ConnectedSpace M]

theorem response_face_chart (B : ℝ) (hb : 0 ≤ B) (p : M) (hp : p ∈ frontier A.cut) :
    ∃ e : SmoothCoordinateChart M, p ∈ e.chart.source ∧ e.chart p = 0 ∧
    ∃ a : ℝ, A.ResponseFace e a ∧ (∃ r : ℝ, Nonempty (A.ResponseTrace data e r (a/4))) ∧
    ∃ K > (0:ℝ), ∀ i : A.BoundedInput B,
        ChartMassBound (A.scalarFamily B i ∘ e.chart.symm) 0 (upperHalfSpace 0) a K := by
  let : SecondCountableTopology M := second_countable_of_two_end_cut A.c A.b A.R A.T A.compact
  obtain ⟨L,hl,bd⟩ := A.scalar_uniform_C1 B hb
  obtain ⟨e,r,hr,src,center,target,side,mixed,cut,hcut,hsupp,hsource,_,hone,range,
      inverse,hinverse,hinv,C,hC,dom,graph,generators,trace,_⟩ :=
    prepared_two_end_localized_H01_map data data A.c A.b A.r₁ A.r₂ A.rate A.geom
      A.R A.T A.hR A.hT A.largeR A.largeT A.compactInterior p hp
  let U := openUpperHalfBall 0 (0:SpatialPoint) r
  have targetSub : U ⊆ closedBall (0:SpatialPoint) r := inter_subset_left.trans ball_subset_closedBall
  have smaller := (Measure.map_mono (Measure.restrict_mono_set volume targetSub) hinverse).trans dom
  have inside (x : SpatialPoint) (hx : x ∈ U) : e.chart.symm x ∈ interior A.cut := by
    have ht := target (targetSub hx)
    exact (side _ (e.chart.map_target ht)).mpr (by rw [e.chart.right_inv ht];exact hx.2)
  have inclusion : e.chart.symm '' U ⊆ interior A.cut := Set.image_subset_iff.mpr inside
  have values (u : IntrinsicH1 data (interior A.cut) A.compactInterior) :
      (graph u 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 0 (r/4))]
        (valueMap data A.compactInterior u : M → ℝ) ∘ e.chart.symm :=
    inner_graph_value_ae data A.compactInterior e r (r/4) (by linarith) target cut hcut hsupp hsource
      (fun y hy => hone y (ball_subset_closedBall hy)) graph generators inverse hinverse hinv C hC dom u
  obtain ⟨H,hH,bound⟩ := exists_localized_C1_graph_gradient_bound data A.compactInterior (interior A.cut)
    isOpen_interior e (fun x _ => A.geom.interior x) U (isOpen_openUpperHalfBall 0 0 r)
    (closedBall (0:SpatialPoint) r) (isCompact_closedBall _ _) ⟨0,mem_closedBall_self hr.le⟩
    targetSub target inside cut hcut hsupp hsource range graph (fun u => H01_le_W12 _ (trace u))
    generators inverse hinverse (fun y hy => hinv (targetSub hy)) C hC smaller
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

  refine ⟨e,src,center,a,⟨ha,ha1,sm.trans target,side,fun i j hij y hy => mixed i j hij y (sm hy)⟩,
    ⟨r,⟨⟨by linarith,graph,trace,?_,?_⟩⟩⟩,K,hK,?_⟩
  · intro u Y hY
    let V := openUpperHalfBall 0 (0:SpatialPoint) (a/4)
    have sub : V ⊆ openUpperHalfBall 0 0 (r/4) := inter_subset_inter_left _ (ball_subset_ball (by linarith))
    have sub' : V ⊆ U := inter_subset_inter_left _ (ball_subset_ball (by linarith))
    have hq : QuasiMeasurePreserving inverse (volume.restrict V) data.volume :=
      ⟨hinverse.aemeasurable,Measure.absolutelyContinuous_of_le_smul
        ((Measure.map_mono (Measure.restrict_mono_set volume sub') hinverse).trans smaller)⟩
    have rep := (ae_restrict_iff' isOpen_interior.measurableSet).mp hY
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (values u),hq.tendsto_ae.eventually rep,
      ae_restrict_mem (isOpen_openUpperHalfBall 0 (0:SpatialPoint) (a/4)).measurableSet] with x hv he hx
    rw [hinv (targetSub (sub' hx))] at he
    exact hv.trans (he (inside x (sub' hx)))
  · intro g i
    exact generator_partials_on_inner_halfBall data A.compactInterior e r (a/4) (by linarith)
      target cut hcut hsupp hsource
      (fun y hy => hone y (ball_subset_closedBall (ball_subset_ball (by linarith) hy))) graph generators g i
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
