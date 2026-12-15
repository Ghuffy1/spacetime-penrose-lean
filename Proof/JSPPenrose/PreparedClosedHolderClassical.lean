import JSPPenrose.PreparedClosedHolderFirstSolution
import JSPPenrose.C1CapillaryClassicalRepresentative
import JSPPenrose.PreparedClassicalFirstUnique

/-! Existence up to the two faces and comparison for the first scalar equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace JSPPenrose.ChartComparison
open Bundle Set Filter MeasureTheory Manifold Metric FixedProfileJet OuterAtlas ManifoldMixedGraph IntrinsicH1
open EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance closedHolderClassicalMeas : MeasurableSpace M := borel M
local instance closedHolderClassicalBorel : BorelSpace M := ⟨rfl⟩

theorem prepared_closed_holder_classical_first (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ hd : UniqueMDiffOn (𝓡∂ 3) D,
    ∃ hi : closure (interior D) ⊆ D,
    ∀ (Z : M → ℝ) (hZ : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D) (n τ : ℝ) (hn : 4 ≤ n), 0 < τ →
    CutChartGradientHolder D Z →
    ∃ (F : M → ℝ), Continuous F ∧ (∀ x ∉ interior D, F x = 0) ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D ∧ ClassicalCapillaryFirstOn data D Z F n 0 τ ∧
      (∀ H : M → ℝ, Continuous H → (∀ x ∉ interior D, H x = 0) →
        ClassicalCapillaryFirstOn data D Z H n 0 τ → H = F) ∧
      ∃ u : IntrinsicH1 data (interior D) hc,
        F =ᵐ[data.volume.restrict (interior D)] valueMap data hc u ∧
        ∀ (Y : M → ℝ) (hY : Continuous Y), EqOn Y Z D → ∀ v,
          profileFluxFunctional data hc n (by linarith only [hn]) Y hY u v +
            τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
            inner ℝ (profileSourceWithin data hc D hd hi n (by linarith only [hn]) Z hZ u)
              (valueMap data hc v) := by
  intro D
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial
    geometry.first_exterior geometry.second_exterior
  obtain ⟨hc,hd,hi,first⟩ := prepared_closed_holder_first_solution seed data c b r₁ r₂ rate geometry
    R T hR hT largeR largeT
  refine ⟨hc,hd,hi,?_⟩
  intro Z hZ n τ hn hτ holder
  have npos : 0 < n := by linarith only [hn]
  obtain ⟨⟨Y,hY,agree⟩,u,F,contF,zeroF,rep,reg,_,weak⟩ := first Z hZ n τ hn hτ holder
  have intr (p : M) (_ : p ∈ interior D) := geometry.interior p
  have classicalY : ClassicalCapillaryFirstOn data D Y F n 0 τ := by
    refine classical_capillary_of_weak_C2_with_C1 data D hc hd hi intr n npos Y hY 0 τ u ?_
      F (reg.mono interior_subset) rep
    intro v
    rw [zero_mul, add_zero,
      profileSourceWithin_congr_prescribed data hc D hd hi n npos Y hY.contMDiffOn hZ agree u]
    exact weak Y hY.continuous agree v
  have eqF : ClassicalCapillaryFirstOn data D Z F n 0 τ := by
    intro e
    obtain ⟨height,fields⟩ := classicalY e
    refine ⟨height,?_⟩
    intro x hx inside
    obtain ⟨smooth,implicit,equation⟩ := fields x hx inside
    exact ⟨smooth,implicit.trans (agree (interior_subset inside)),equation⟩
  refine ⟨F,contF,zeroF,reg,eqF,?_,u,rep,weak⟩
  intro H contH zeroH eqH
  have leH := classical_capillary_first_comparison data compact intr npos le_rfl hτ
    contF.continuousOn contH.continuousOn
    (fun p _ hp => by rw [zeroF p hp,zeroH p hp]) eqF eqH
  have leF := classical_capillary_first_comparison data compact intr npos le_rfl hτ
    contH.continuousOn contF.continuousOn
    (fun p _ hp => by rw [zeroH p hp,zeroF p hp]) eqH eqF
  funext p
  by_cases inside : p ∈ interior D
  · exact le_antisymm (leF p (interior_subset inside)) (leH p (interior_subset inside))
  · rw [zeroH p inside,zeroF p inside]

end JSPPenrose.ChartComparison
