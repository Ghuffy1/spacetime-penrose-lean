import JSPPenrose.PreparedTwoEndBoundaryGraph
import JSPPenrose.ProfileC1ChartBoundary
import JSPPenrose.CoordinateRepresentativeNeighborhood
import JSPPenrose.RelativeRepresentativeGluing
import JSPPenrose.IntrinsicRepresentativeGradientBound
import ClosedCutGeometry

/-! A continuous bounded-gradient first solution is continuously differentiable
on the closed two-ended cut, including at both artificial boundary spheres. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace JSPPenrose.ChartComparison
open Bundle Set Filter MeasureTheory Manifold Metric FixedProfileJet OuterAtlas ManifoldMixedGraph IntrinsicH1
open EllipticPdes.Sobolev NeumannReflection ManifoldMixedGraph.ArtificialDirichlet
open scoped Topology Manifold ContDiff RealInnerProductSpace ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance closedRegMeas : MeasurableSpace M := borel M
local instance closedRegBorel : BorelSpace M := ⟨rfl⟩

theorem prepared_C1_first_regular_on_closed_cut (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∀ (hc : IsCompact (closure (interior D))) (hd : UniqueMDiffOn (𝓡∂ 3) D)
      (hi : closure (interior D) ⊆ D) (n τ : ℝ) (hn : 0 < n) (Z : M → ℝ)
      (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z) (u : IntrinsicH1 data (interior D) hc) (F : M → ℝ),
      Continuous F → (F =ᵐ[data.volume.restrict (interior D)] valueMap data hc u) →
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 F (interior D) →
      (∃ G ≥ (0 : ℝ), ∀ x ∈ interior D, data.tangentNorm x (data.gradient F x) ≤ G) →
      (∀ v, profileFluxFunctional data hc n hn Z hZ.continuous u v +
        τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
        inner ℝ (profileSourceWithin data hc D hd hi n hn Z hZ.contMDiffOn u) (valueMap data hc v)) →
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 F D := by
  intro D hc hd hi n τ hn Z hZ u F cont rep interiorReg gradBound weak
  obtain ⟨G,hG,grad⟩ := gradBound
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial
    geometry.first_exterior geometry.second_exterior
  let : SecondCountableTopology M := second_countable_of_two_end_cut c b R T compact
  let : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  have core := geometry.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT))
  have dense : closure (interior D) = D := two_end_closure_interior c b geometry.disjoint R T hR hT core
  obtain ⟨B,hB⟩ := compact.exists_bound_of_continuousOn cont.continuousOn
  let V := max B 0
  have hV : 0 ≤ V := le_max_right _ _
  have height (x : M) (hx : x ∈ interior D) : |F x| ≤ V := by
    simpa only [Real.norm_eq_abs] using (hB x (interior_subset hx)).trans (le_max_left _ _)
  have heightAE : ∀ᵐ x ∂data.volume, |valueMap data hc u x| ≤ V := by
    filter_upwards [(ae_restrict_iff' isOpen_interior.measurableSet).mp rep,
      valueMap_zero_off_open_domain data isOpen_interior hc u] with x hin hout
    by_cases hx : x ∈ interior D
    · simpa only [← hin hx] using height x hx
    · simpa only [hout hx,abs_zero] using hV
  intro p hp
  by_cases inside : p ∈ interior D
  · exact ((interiorReg p inside).contMDiffAt (isOpen_interior.mem_nhds inside)).contMDiffWithinAt
  obtain ⟨e,r,hr,source,center,target,side,inclusion,mixed,inverse,hinverse,hinv,K,hK,dom,
    graph,trace,values,C,hC,bound⟩ := prepared_two_end_boundary_graph seed data c b r₁ r₂ rate geometry
      R T hR hT largeR largeT hc p ⟨subset_closure hp,inside⟩
  have targetSub : openUpperHalfBall 0 0 r ⊆ closedBall (0 : SpatialPoint) r :=
    inter_subset_left.trans ball_subset_closedBall
  have smaller := (Measure.map_mono (Measure.restrict_mono_set volume targetSub) hinverse).trans dom
  obtain ⟨scalar,reg,scalarValue,_,_,_,_⟩ := exists_C1_prescribed_chart_boundary_representative
    data isOpen_interior hc D hd hi Subset.rfl e (fun x _ => geometry.interior x)
    r hr target inclusion mixed inverse hinverse (fun y hy => hinv (targetSub hy)) K hK smaller
    graph trace values n hn Z hZ τ u weak V hV heightAE (C*(V+G)) (mul_nonneg hC (add_nonneg hV hG))
    (bound u F interiorReg rep V G hV hG height grad)
  let a := r/32
  have ha : 0 < a := div_pos hr (by norm_num)
  have sub : openUpperHalfBall (0 : SpatialIndex) 0 a ⊆ openUpperHalfBall 0 0 (r/4) :=
    inter_subset_inter_left _ (ball_subset_ball (by dsimp [a]; linarith))
  have localAE : scalar =ᵐ[volume.restrict (openUpperHalfBall 0 0 a)]
      (valueMap data hc u : M → ℝ) ∘ e.chart.symm :=
    scalarValue.trans (ae_restrict_of_ae_restrict_of_subset sub (values u))
  let U := e.representativeNeighborhood (ball (0 : SpatialPoint) a)
  have openU : IsOpen U := e.isOpen_representativeNeighborhood isOpen_ball
  have hpU : p ∈ U := by
    refine ⟨source,?_⟩
    change e.chart p ∈ ball (0 : SpatialPoint) a
    rw [center]
    exact mem_ball_self ha
  have smoothU : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 (scalar ∘ e.chart) U :=
    e.representative_contMDiffOn_intrinsic_neighborhood isOpen_ball 1 (by simp) scalar reg
  have region : e.representativeNeighborhood (openUpperHalfBall 0 0 a) = U ∩ interior D := by
    ext x
    constructor
    · rintro ⟨hs,hball,hpos⟩
      exact ⟨⟨hs,hball⟩,(side x hs).mpr hpos⟩
    · rintro ⟨⟨hs,hball⟩,hdom⟩
      exact ⟨hs,hball,(side x hs).mp hdom⟩
  have agrees : scalar ∘ e.chart =ᵐ[data.volume.restrict (U ∩ interior D)] valueMap data hc u := by
    rw [← region]
    exact e.representative_ae_on_intrinsic_neighborhood data (fun x _ => geometry.interior x)
      (isOpen_openUpperHalfBall 0 0 a) _ scalar localAE
  have same := ContinuousRepresentativeGluing.eqOn_relative_overlap_of_interior_ae
    D (le_of_eq dense.symm) isOpen_univ openU (valueMap data hc u : M → ℝ) F (scalar ∘ e.chart)
    cont.continuousOn (smoothU.continuousOn.mono inter_subset_left) (by simpa only [univ_inter] using rep) agrees
  have agreeOnCut : EqOn F (scalar ∘ e.chart) (U ∩ D) := by simpa only [univ_inter] using same
  have near : U ∩ D ∈ 𝓝[D] p := inter_mem (mem_nhdsWithin_of_mem_nhds (openU.mem_nhds hpU)) self_mem_nhdsWithin
  exact (((smoothU.mono inter_subset_left).congr agreeOnCut) p ⟨hpU,hp⟩).mono_of_mem_nhdsWithin near
end JSPPenrose.ChartComparison
