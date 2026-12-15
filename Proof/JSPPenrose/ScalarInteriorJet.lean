import JSPPenrose.CommonCutJet
import JSPPenrose.HomotopyInteriorHolder

/-! Common coordinate derivatives on balls in the open cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open NonlinearEvans ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ScalarInteriorJetMeas : MeasurableSpace M := borel M
local instance ScalarInteriorJetBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

variable [ConnectedSpace M]

theorem scalar_interior_jet (B : ℝ) (hb : 0 ≤ B) (center : M) (hcenter : center ∈ interior A.cut) :
    CommonJetAt A.cut (A.scalarFamily B) center := by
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
  obtain ⟨α,hα,_,K,hK,hold⟩ := exists_homotopy_interior_holder data hopen hcompact A.cut
    A.uniqueMDiff A.denseInterior.subset Subset.rfl chart hchartInterior base radius hradius htarget
    hinside inverse hinverse hinverseSmall measureBound hmeasureBound hmeasureSmall graphMap hgraph
    hgraphValue A.n A.positive A.τ B B L L hb hb hl.le hl.le
  refine ⟨chart,hcenterSource,radius/4,by positivity,α,hα,3*K,by positivity,?_⟩
  rintro ⟨⟨s,Z⟩,hZ⟩
  let F := A.scalar s Z
  obtain ⟨Y,reg,_,vals,grad,u,rep,eq,h₀,h₁⟩ := A.scalar_weak_path hb hl.le s Z hZ (bd s Z hZ)
  have regular : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 F.val domain := F.regular.mono interior_subset
  have bnd := hold s Y reg vals grad u eq h₀ h₁ F.val regular rep
  refine ⟨F.val ∘ chart.chart.symm,?_,?_,bnd.2⟩
  · intro x hx
    have hit : x ∈ closedBall base radius :=
      ball_subset_closedBall (ball_subset_ball (by linarith : radius/4 ≤ radius) hx)
    have inside := hinside (mem_image_of_mem _ hit)
    exact (chart.scalar_contDiffAt_of_contMDiffAt_one F.val (htarget hit)
      (regular.contMDiffAt (hopen.mem_nhds inside))).contDiffWithinAt
  · intro p hp
    change F.val p = F.val (chart.chart.symm (chart.chart p))
    rw [chart.chart.left_inv hp.1.1]

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
