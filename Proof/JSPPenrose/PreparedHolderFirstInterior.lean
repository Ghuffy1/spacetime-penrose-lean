import JSPPenrose.C1HolderProfileC2Regularity
import JSPPenrose.PreparedClosedFirstSolution

/-! First solutions for ambient C¹ data with locally Hölder gradient on
the interior of the actual two-ended cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace JSPPenrose.ChartComparison
open Bundle Set Filter MeasureTheory Manifold Metric FixedProfileJet OuterAtlas ManifoldMixedGraph IntrinsicH1
open EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance preparedHolderMeas : MeasurableSpace M := borel M
local instance preparedHolderBorel : BorelSpace M := ⟨rfl⟩

theorem prepared_holder_first_interior (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ hd : UniqueMDiffOn (𝓡∂ 3) D,
    ∃ hi : closure (interior D) ⊆ D, ∃ E : Set M, IsCompact E ∧ D ⊆ E ∧
    ∀ (n τ V G : ℝ) (hn : 4 ≤ n), 0 < τ → 0 ≤ V → 0 ≤ G → ∃ L ≥ (0 : ℝ),
      ∀ (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z), (∀ x ∈ D, |Z x| ≤ V) →
      (∀ x ∈ E, data.tangentNorm x (data.gradient Z x) ≤ G) →
      (∀ x ∈ interior D, ∃ r > (0 : ℝ), ∃ K α : ℝ≥0, 0 < α ∧ HolderOnWith K α
        (gradient (Z ∘ (interiorSmoothCoordinateChart x).chart.symm))
        (closedBall ((interiorSmoothCoordinateChart x).chart x) r)) →
      ∃ u : IntrinsicH1 data (interior D) hc, ∃ F : M → ℝ, Continuous F ∧
        (∀ x ∉ interior D, F x = 0) ∧ (F =ᵐ[data.volume.restrict (interior D)] valueMap data hc u) ∧
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 F D ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (interior D) ∧
        (∀ x ∈ D, data.tangentNorm x (data.gradientWithin D F x) ≤ L) ∧
        ∀ v, profileFluxFunctional data hc n (by linarith only [hn]) Z hZ.continuous u v +
          τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
          inner ℝ (profileSourceWithin data hc D hd hi n (by linarith only [hn]) Z hZ.contMDiffOn u)
            (valueMap data hc v) := by
  intro D
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial
    geometry.first_exterior geometry.second_exterior
  let : SecondCountableTopology M := second_countable_of_two_end_cut c b R T compact
  obtain ⟨hc,hd,hi,E,hE,sub,first⟩ := prepared_C1_first_common_closed_gradient seed data c b
    r₁ r₂ rate geometry R T hR hT largeR largeT
  refine ⟨hc,hd,hi,E,hE,sub,?_⟩
  intro n τ V G hn hτ hV hG
  obtain ⟨L,hL,solve⟩ := first n τ V G hn hτ hV hG
  refine ⟨L,hL,?_⟩
  intro Z hZ vals slopes holder
  obtain ⟨u,F,cont,off,rep,closedReg,slope,weak⟩ := solve Z hZ vals slopes
  have regular := closedReg.mono interior_subset
  have physicalSlope (p : M) (hp : p ∈ interior D) : data.tangentNorm p (data.gradient F p) ≤ L := by
    have bound : data.tangentNorm p (data.gradientWithin D F p) ≤ L := slope p (interior_subset hp)
    rwa [data.gradientWithin_eq_gradient_of_mem_interior D F hp] at bound
  have slopeAE := gradientMagnitude_le_on_cut data isOpen_interior hc u F regular rep
    (fun p _ => geometry.interior p) L hL physicalSlope
  obtain ⟨B,hB⟩ := compact.exists_bound_of_continuousOn cont.continuousOn
  have heightAE : ∀ᵐ x ∂data.volume, |valueMap data hc u x| ≤ max B 0 := by
    filter_upwards [(ae_restrict_iff' isOpen_interior.measurableSet).mp rep,
      valueMap_zero_off_open_domain data isOpen_interior hc u] with x hin hout
    by_cases hx : x ∈ interior D
    · rw [← hin hx]
      simpa only [Real.norm_eq_abs] using (hB x (interior_subset hx)).trans (le_max_left B 0)
    · rw [hout hx,abs_zero]
      exact le_max_right _ _
  have interiorReg := continuous_C1_holder_profile_representative_C2 data isOpen_interior hc D hd hi
    Subset.rfl (fun x _ => geometry.interior x) n (by linarith only [hn]) Z hZ holder τ L hL u
    (max B 0) (le_max_right _ _) heightAE slopeAE weak F cont.continuousOn rep
  exact ⟨u,F,cont,off,rep,closedReg,interiorReg,slope,weak⟩
end JSPPenrose.ChartComparison
