import JSPPenrose.PreparedFirstClosedBoundaryRegularity
import JSPPenrose.PreparedClosedC1PrescriptionFirst

/-! Existence on the closed cut. The derivative bound is retained at the
spheres for the derivative taken within the cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace JSPPenrose.ChartComparison
open Bundle Set Filter MeasureTheory Manifold Metric FixedProfileJet OuterAtlas ManifoldMixedGraph IntrinsicH1
open EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance closedSolutionMeas : MeasurableSpace M := borel M
local instance closedSolutionBorel : BorelSpace M := ⟨rfl⟩

private theorem derivative_bound_on_closure (data : SmoothInitialData M) (D : Set M)
    (hd : UniqueMDiffOn (𝓡∂ 3) D) (dense : closure (interior D) = D)
    (F : M → ℝ) (hF : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 F D) (L : ℝ)
    (hL : ∀ p ∈ interior D, data.tangentNorm p (data.gradient F p) ≤ L) :
    ∀ p ∈ D, data.tangentNorm p (data.gradientWithin D F p) ≤ L := by
  let g := fun x => data.tangentNorm x (data.gradientWithin D F x)
  have cont : ContinuousOn g D := data.gradientWithin_norm_continuousOn hd hF
  have sat : EqOn (fun x => min (g x) L) g (interior D) := by
    intro x hx
    apply min_eq_left
    change data.tangentNorm x (data.gradientWithin D F x) ≤ L
    rw [data.gradientWithin_eq_gradient_of_uniqueMDiffAt (hd x (interior_subset hx))
      (((hF x (interior_subset hx)).contMDiffAt (mem_interior_iff_mem_nhds.mp hx)).mdifferentiableAt one_ne_zero)]
    exact hL x hx
  have contMin : ContinuousOn (fun x => min (g x) L) D :=
    continuous_min.comp_continuousOn (cont.prodMk continuousOn_const)
  have all := sat.of_subset_closure contMin cont interior_subset (le_of_eq dense.symm)
  exact fun x hx => min_eq_left_iff.mp (all hx)

theorem prepared_closed_C1_first_solution (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ hd : UniqueMDiffOn (𝓡∂ 3) D, ∃ hi : closure (interior D) ⊆ D,
    ∀ (Z : M → ℝ) (hZ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D) (n τ : ℝ) (hn : 4 ≤ n), 0 < τ →
    ∃ u : IntrinsicH1 data (interior D) hc, ∃ F : M → ℝ, Continuous F ∧
      (∀ x ∉ interior D, F x = 0) ∧ (F =ᵐ[data.volume.restrict (interior D)] valueMap data hc u) ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 F D ∧
      (∃ L ≥ (0 : ℝ), ∀ x ∈ D, data.tangentNorm x (data.gradientWithin D F x) ≤ L) ∧
      ∀ (Y : M → ℝ) (hY : Continuous Y), EqOn Y Z D → ∀ v,
        profileFluxFunctional data hc n (by linarith only [hn]) Y hY u v +
          τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
        inner ℝ (profileSourceWithin data hc D hd hi n (by linarith only [hn]) Z hZ u) (valueMap data hc v) := by
  intro D
  obtain ⟨hc,hd,hi,first⟩ := prepared_closed_C1_prescription_first seed data c b r₁ r₂ rate geometry
    R T hR hT largeR largeT
  refine ⟨hc,hd,hi,?_⟩
  intro Z hZ n τ hn hτ
  obtain ⟨⟨Y,hY,same⟩,u,F,cont,off,rep,interiorReg,⟨L,hL,grad⟩,weak,_⟩ := first Z hZ n τ hn hτ
  have positive : 0 < n := by linarith only [hn]
  have closedReg := prepared_C1_first_regular_on_closed_cut seed data c b r₁ r₂ rate geometry
    R T hR hT largeR largeT hc hd hi n τ positive Y hY u F cont rep interiorReg ⟨L,hL,grad⟩ (by
      intro v
      rw [profileSourceWithin_congr_prescribed data hc D hd hi n positive Y hY.contMDiffOn hZ same u]
      exact weak Y hY.continuous same v)
  have core := geometry.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT))
  have dense := two_end_closure_interior c b geometry.disjoint R T hR hT core
  exact ⟨u,F,cont,off,rep,closedReg,⟨L,hL,derivative_bound_on_closure data D hd dense F closedReg L grad⟩,weak⟩

theorem prepared_C1_first_common_closed_gradient (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ hd : UniqueMDiffOn (𝓡∂ 3) D,
    ∃ hi : closure (interior D) ⊆ D, ∃ E : Set M, IsCompact E ∧ D ⊆ E ∧
    ∀ (n τ V G : ℝ) (hn : 4 ≤ n), 0 < τ → 0 ≤ V → 0 ≤ G → ∃ L ≥ (0 : ℝ),
      ∀ (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z), (∀ x ∈ D, |Z x| ≤ V) →
      (∀ x ∈ E, data.tangentNorm x (data.gradient Z x) ≤ G) →
      ∃ u : IntrinsicH1 data (interior D) hc, ∃ F : M → ℝ, Continuous F ∧
        (∀ x ∉ interior D, F x = 0) ∧ (F =ᵐ[data.volume.restrict (interior D)] valueMap data hc u) ∧
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 F D ∧
        (∀ x ∈ D, data.tangentNorm x (data.gradientWithin D F x) ≤ L) ∧
        ∀ v, profileFluxFunctional data hc n (by linarith only [hn]) Z hZ.continuous u v +
          τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
          inner ℝ (profileSourceWithin data hc D hd hi n (by linarith only [hn]) Z hZ.contMDiffOn u)
            (valueMap data hc v) := by
  intro D
  obtain ⟨hc,hd,hi,E,hE,sub,first⟩ := prepared_C1_prescription_continuous_first seed data c b
    r₁ r₂ rate geometry R T hR hT largeR largeT
  refine ⟨hc,hd,hi,E,hE,sub,?_⟩
  intro n τ V G hn hτ hV hG
  obtain ⟨L,hL,solve⟩ := first n τ V G hn hτ hV hG
  refine ⟨L,hL,?_⟩
  intro Z hZ vals slopes
  obtain ⟨u,F,cont,off,rep,interiorReg,grad,weak,_⟩ := solve Z hZ vals slopes
  have closedReg := prepared_C1_first_regular_on_closed_cut seed data c b r₁ r₂ rate geometry R T
    hR hT largeR largeT hc hd hi n τ (by linarith only [hn]) Z hZ u F cont rep interiorReg ⟨L,hL,grad⟩ weak
  have core := geometry.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT))
  have dense := two_end_closure_interior c b geometry.disjoint R T hR hT core
  exact ⟨u,F,cont,off,rep,closedReg,derivative_bound_on_closure data D hd dense F closedReg L grad,weak⟩
end JSPPenrose.ChartComparison
