import NormalizedSupportChart
import TwoEndScalarMaximum

/-! The compact tensor support has a common upper bound on the active stage.
All the chart choices precede the solution and both final outer radii. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Metric Filter Manifold OuterAtlas ManifoldMixedGraph ClosedFloorEstimates
open scoped Topology ContDiff Manifold BigOperators
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem two_end_active_support_ceiling (a b : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (r₁ r₂ rate : ℝ) (geom : PreparedHeightGeometry data a b r₁ r₂ rate)
    (core : Set M) (hcore : IsCompact core) (support : ∀ q∉core, data.secondFundamentalForm q=0)
    (n δ τ ε size : ℝ) (hn : 0<n) (hδ : 0<δ) (hτ : 0<τ) (hsize : 0≤size)
    (ρ P₀ P₁ : M → ℝ) (hρ : Continuous ρ) (h₀ : Continuous P₀) (h₁ : Continuous P₁)
    (weights : ∀ q, 0<ρ q ∧ P₀ q∈Icc (0:ℝ) 1 ∧ P₁ q∈Icc (0:ℝ) 1) (penalty : ℝ → ℝ)
    (hp : Continuous penalty) (pr : ∀ t, penalty t∈Icc (0:ℝ) 1) (off : ∀ t, 1≤t → penalty t=0) :
    ∀ L : ℝ, core⊆interior (twoEndTruncation a b L L) →
      ∃ B : ℝ, ∀ R≥L, ∀ T≥L, ∀ s∈Icc (0:ℝ) 1, ∀ F Z : M → ℝ,
      let D := twoEndTruncation a b R T
      let p := reflectedDirichletInput F Z n s δ τ ε size hn ρ P₀ P₁ penalty
      RegularVariationalCut (ProfileHomotopy.dataAt data s) p D →
      (∀ q∈D, -ε≤truncationHeight data D F Z n hn q) → ∀ q∈core, Z q≤B := by
  classical
  intro L hL
  let D₀ := twoEndTruncation a b L L
  have compact (R T : ℝ) : IsCompact (twoEndTruncation a b R T) :=
    isCompact_twoEndTruncation_of_one_cut a b geom.initial geom.first_exterior geom.second_exterior
  let family : Set (M → ℝ) := {Z | ∃ R≥L, ∃ T≥L, ∃ s∈Icc (0:ℝ) 1, ∃ F : M → ℝ,
    let D := twoEndTruncation a b R T
    let p := reflectedDirichletInput F Z n s δ τ ε size hn ρ P₀ P₁ penalty
    RegularVariationalCut (ProfileHomotopy.dataAt data s) p D ∧
    ∀ q∈D, -ε≤truncationHeight data D F Z n hn q}
  have near (q : core) : ∃ N∈𝓝 (q:M), ∃ B : ℝ, ∀ Z∈family, ∀ p∈N, Z p≤B := by
    obtain ⟨c,src,center,r,hr,U,openU,target,map,outer,normalized⟩ :=
      normalized_interior_source_chart data D₀ q (hL q.2) (geom.interior q) ρ hρ (weights q).1
    obtain ⟨B,ceil⟩ := two_end_active_chart_ceiling data core hcore support a b compact geom.interior
      n δ τ ε size (ρ q/2) hn hδ hτ hsize (half_pos (weights q).1) penalty hp pr off c 0 r hr U openU target outer
      (fun y hy => ⟨(normalized y hy).1,(normalized y hy).2.1⟩)
    let N := c.chart.source ∩ c.chart ⁻¹' ball (0:SpatialPoint) r
    have openN : IsOpen N := c.chart.continuousOn.isOpen_inter_preimage c.chart.open_source isOpen_ball
    have inN : (q:M)∈N := ⟨src,by simpa only [mem_preimage,center] using (mem_ball_self hr : (0:SpatialPoint)∈ball 0 r)⟩
    refine ⟨N,openN.mem_nhds inN,B,?_⟩
    rintro Z ⟨R,hR,T,hT,s,path,F,sol,floor⟩ p ⟨pSrc,pBall⟩
    have incl : interior D₀⊆interior (twoEndTruncation a b R T) := interior_mono (twoEndTruncation_mono a b hR hT)
    have h := ceil R T s path F Z ρ P₀ P₁ hρ h₀ h₁ (fun y hy => (normalized y hy).2.2)
      (fun y hy => incl (map hy)) sol (fun y hy => ⟨floor y hy,(weights y).1.le,(weights y).2⟩) (c.chart p) pBall
    simpa only [c.chart.left_inv pSrc] using h
  choose N nhood bound localBound using near
  obtain ⟨atlas,cover⟩ := hcore.elim_nhds_subcover' (fun p hp => N ⟨p,hp⟩) (fun p hp => nhood ⟨p,hp⟩)
  refine ⟨∑ q∈atlas, |bound q|,?_⟩
  intro R hR T hT s path F Z D p sol floor q hq
  obtain ⟨v,hv,hqv⟩ := mem_iUnion₂.mp (cover hq)
  have member : Z∈family := ⟨R,hR,T,hT,s,path,F,sol,floor⟩
  exact ((localBound v Z member q hqv).trans (le_abs_self _)).trans
    (Finset.single_le_sum (fun v _ => abs_nonneg (bound v)) hv)

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.two_end_active_support_ceiling
