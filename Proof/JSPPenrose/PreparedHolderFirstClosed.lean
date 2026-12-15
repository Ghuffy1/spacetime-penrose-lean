import JSPPenrose.CutChartGradientHolder
import JSPPenrose.ProfileHolderChartBoundaryC2
import JSPPenrose.ClosedHalfBallIntrinsicTransfer

/-! First scalar solve at zero viscosity up to both artificial boundary faces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace JSPPenrose.ChartComparison
open Bundle Set Filter MeasureTheory Manifold Metric FixedProfileJet OuterAtlas ManifoldMixedGraph IntrinsicH1
open EllipticPdes.Sobolev NeumannReflection ManifoldMixedGraph.ArtificialDirichlet
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance preparedClosedHolderMeas : MeasurableSpace M := borel M
local instance preparedClosedHolderBorel : BorelSpace M := ⟨rfl⟩

theorem prepared_holder_first_closed (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ hd : UniqueMDiffOn (𝓡∂ 3) D,
    ∃ hi : closure (interior D) ⊆ D, ∃ E : Set M, IsCompact E ∧ D ⊆ E ∧
    ∀ (n τ V G : ℝ) (hn : 4 ≤ n), 0 < τ → 0 ≤ V → 0 ≤ G → ∃ L ≥ (0 : ℝ),
      ∀ (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z), (∀ x ∈ D, |Z x| ≤ V) →
      (∀ x ∈ E, data.tangentNorm x (data.gradient Z x) ≤ G) →
      CutChartGradientHolder D Z →
      ∃ u : IntrinsicH1 data (interior D) hc, ∃ F : M → ℝ, Continuous F ∧
        (∀ x ∉ interior D, F x = 0) ∧ (F =ᵐ[data.volume.restrict (interior D)] valueMap data hc u) ∧
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D ∧
        (∀ x ∈ D, data.tangentNorm x (data.gradientWithin D F x) ≤ L) ∧
        ∀ v, profileFluxFunctional data hc n (by linarith only [hn]) Z hZ.continuous u v +
          τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
          inner ℝ (profileSourceWithin data hc D hd hi n (by linarith only [hn]) Z hZ.contMDiffOn u)
            (valueMap data hc v) := by

  intro D
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial
    geometry.first_exterior geometry.second_exterior
  let : SecondCountableTopology M := second_countable_of_two_end_cut c b R T compact
  have core := geometry.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT))
  have dense : closure (interior D) = D := two_end_closure_interior c b geometry.disjoint R T hR hT core
  obtain ⟨hc,hd,hi,E,hE,sub,first⟩ := prepared_holder_first_interior seed data c b
    r₁ r₂ rate geometry R T hR hT largeR largeT
  refine ⟨hc,hd,hi,E,hE,sub,?_⟩
  intro n τ V G hn hτ hV hG
  obtain ⟨L,hL,solve⟩ := first n τ V G hn hτ hV hG
  refine ⟨L,hL,?_⟩
  intro Z hZ vals slopes holder
  obtain ⟨u,F,cont,off,rep,closedReg,interiorReg,slope,weak⟩ := solve Z hZ vals slopes
    (fun x hx => holder.interior_gradient x hx (geometry.interior x))
  refine ⟨u,F,cont,off,rep,?_,slope,weak⟩
  have regular : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 F (interior D) := closedReg.mono interior_subset
  have physicalSlope (p : M) (hp : p ∈ interior D) : data.tangentNorm p (data.gradient F p) ≤ L := by
    have bound : data.tangentNorm p (data.gradientWithin D F p) ≤ L := slope p (interior_subset hp)
    rwa [data.gradientWithin_eq_gradient_of_mem_interior D F hp] at bound
  obtain ⟨B,hB⟩ := compact.exists_bound_of_continuousOn cont.continuousOn
  let A := max B 0
  have hA : 0 ≤ A := le_max_right _ _
  have height (x : M) (hx : x ∈ interior D) : |F x| ≤ A := by
    simpa only [Real.norm_eq_abs] using (hB x (interior_subset hx)).trans (le_max_left _ _)
  have heightAE : ∀ᵐ x ∂data.volume, |valueMap data hc u x| ≤ A := by
    filter_upwards [(ae_restrict_iff' isOpen_interior.measurableSet).mp rep,
      valueMap_zero_off_open_domain data isOpen_interior hc u] with x hin hout
    by_cases hx : x ∈ interior D
    · simpa only [← hin hx] using height x hx
    · simpa only [hout hx,abs_zero] using hA
  intro p hp
  by_cases inside : p ∈ interior D
  · exact ((interiorReg p inside).contMDiffAt (isOpen_interior.mem_nhds inside)).contMDiffWithinAt
  obtain ⟨e,r,hr,src,center,target,side,inclusion,mixed,inverse,hinverse,hinv,K,hK,dom,
    graph,trace,values,C,hC,bound⟩ := prepared_two_end_boundary_graph seed data c b r₁ r₂ rate geometry
      R T hR hT largeR largeT hc p ⟨subset_closure hp,inside⟩
  have targetSub : openUpperHalfBall 0 0 r ⊆ closedBall (0 : SpatialPoint) r :=
    inter_subset_left.trans ball_subset_closedBall
  have smaller := (Measure.map_mono (Measure.restrict_mono_set volume targetSub) hinverse).trans dom
  obtain ⟨H,β,hβ,hgradZ⟩ := holder.upper_gradient hZ e r (r/4/8) hr (by linarith) target inclusion
  obtain ⟨a,ha,small,scalar,reg,reg2,scalarValue⟩ := exists_holder_chart_boundary_C2
    data isOpen_interior hc D hd hi Subset.rfl e (fun x _ => geometry.interior x)
    r hr target inclusion mixed inverse hinverse (fun y hy => hinv (targetSub hy)) K hK smaller
    graph trace values n (by linarith only [hn]) Z hZ τ u weak A hA heightAE
    (C*(A+L)) (mul_nonneg hC (add_nonneg hA hL))
    (bound u F regular rep A L hA hL height physicalSlope) H β hβ hgradZ
  have subSmall : openUpperHalfBall (0 : SpatialIndex) 0 a ⊆ openUpperHalfBall 0 0 (r/4) :=
    inter_subset_inter_left _ (ball_subset_ball (by linarith))
  exact contMDiffWithinAt_two_of_closed_half_ball data geometry.interior D dense F
    (valueMap data hc u : M → ℝ) cont rep p hp e src center side a ha scalar reg reg2
    (scalarValue.trans (ae_restrict_of_ae_restrict_of_subset subSmall (values u)))

end JSPPenrose.ChartComparison
