import JSPPenrose.CutHessianMass

/-! Uniform squared-Hessian integral on shrinking balls strictly inside the cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open NonlinearEvans ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ScalarInteriorMassMeas : MeasurableSpace M := borel M
local instance ScalarInteriorMassBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

variable [ConnectedSpace M]
theorem scalar_interior_mass (B : ℝ) (hb : 0 ≤ B) (center : M) (hcenter : center ∈ interior A.cut) :
    let e := interiorSmoothCoordinateChart center
    ∃ a > (0:ℝ), a ≤ 1 ∧ closedBall (e.chart center) (2*a) ⊆ e.chart.target ∧
      e.chart.symm '' closedBall (e.chart center) (2*a) ⊆ interior A.cut ∧
      ∃ K > (0:ℝ), ∀ i : A.BoundedInput B,
        ChartMassBound (A.scalarFamily B i ∘ e.chart.symm) (e.chart center) univ a K := by
  dsimp only
  let : SecondCountableTopology M := second_countable_of_two_end_cut A.c A.b A.R A.T A.compact
  let domain := interior A.cut
  have hopen : IsOpen domain := isOpen_interior
  have hcompact := A.compactInterior
  have hinterior := A.geom.interior center
  let chart := interiorSmoothCoordinateChart center
  let base := chart.chart center
  have hcenterSource : center ∈ chart.chart.source := mem_interiorSmoothCoordinateChart_source hinterior
  have hchartInterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point :=
    fun point hpoint => interiorEuclideanChart_source_subset_interior center hpoint
  obtain ⟨outerRadius, houterRadius, houterTarget, inverse, hinverse, hinverseEq,
      measureBound, hmeasureBound, hdomination, outerGraph, houterGraph, _, houterValue, _, _⟩ :=
    exists_interior_local_coordinate_map data hcompact center hinterior
  have hdomainNhds : chart.chart.symm ⁻¹' domain ∈ 𝓝 base :=
    chart.chart.tendsto_symm hcenterSource (hopen.mem_nhds hcenter)
  obtain ⟨radius, hradius, hclosed⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ball_mem_nhds base houterRadius) hdomainNhds)
  have hsubset : ball base radius ⊆ ball base outerRadius :=
    fun point hpoint => (hclosed (ball_subset_closedBall hpoint)).1
  have htarget : closedBall base radius ⊆ chart.chart.target :=
    fun point hpoint => houterTarget (ball_subset_closedBall (hclosed hpoint).1)
  have hinside : chart.chart.symm '' closedBall base radius ⊆ domain := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact (hclosed hpoint).2
  let graphMap := (localGraphRestriction isOpen_ball.measurableSet (ball base radius)).comp outerGraph
  have hgraph : ∀ value, graphMap value ∈ W12 (ball base radius) :=
    fun value => localGraphRestriction_mem_W12 isOpen_ball.measurableSet isOpen_ball.measurableSet
      hsubset (outerGraph value) (houterGraph value)
  have hgraphValue : ∀ value, (graphMap value 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] (valueMap data hcompact value : M → ℝ) ∘ chart.chart.symm := by
    intro value
    exact (localGraphRestriction_ae isOpen_ball.measurableSet isOpen_ball.measurableSet hsubset
      (outerGraph value) 0).trans (ae_restrict_of_ae_restrict_of_subset hsubset (houterValue value))
  have hinverseSmall : EqOn inverse chart.chart.symm (ball base radius) :=
    fun point hpoint => hinverseEq point (hsubset hpoint)
  have hmeasureSmall : Measure.map inverse (volume.restrict (ball base radius)) ≤ measureBound • data.volume :=
    (Measure.map_mono (Measure.restrict_mono_set volume hsubset) hinverse).trans hdomination

  obtain ⟨L,hl,bd⟩ := A.scalar_uniform_C1 B hb
  obtain ⟨a,ha,ha8,ha1,K,hK,hold⟩ := exists_homotopy_interior_hessian_growth data hopen hcompact A.cut
    A.uniqueMDiff A.denseInterior.subset Subset.rfl chart hchartInterior base radius hradius htarget
    hinside inverse hinverse hinverseSmall measureBound hmeasureBound hmeasureSmall graphMap hgraph
    hgraphValue A.n A.positive A.τ B B L L hb hb hl.le hl.le
  have sm : closedBall base (2*a) ⊆ closedBall base radius :=
    closedBall_subset_closedBall (by linarith)
  refine ⟨a,ha,ha1,sm.trans htarget,(image_mono sm).trans hinside,K,hK,?_⟩
  rintro ⟨⟨s,Z⟩,hZ⟩
  let F := A.scalar s Z
  obtain ⟨Y,reg,_,vals,grad,u,rep,eq,h₀,h₁⟩ := A.scalar_weak_path hb hl.le s Z hZ (bd s Z hZ)
  have regular : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 F.val domain := F.regular.mono interior_subset
  have bnd := hold s Y reg vals grad u eq h₀ h₁ F.val regular rep
  exact A.scalar_mass_of_extension B ⟨(s,Z),hZ⟩ chart base univ a K (F.val ∘ chart.chart.symm)
    (ball_subset_closedBall.trans (sm.trans htarget))
    (fun x hx _ => hinside (mem_image_of_mem _ (sm (ball_subset_closedBall hx))))
    (fun _ _ _ => rfl) (fun c hc => bnd c (ball_subset_ball ha8 hc))

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
