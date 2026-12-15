import JSPPenrose.PreparedCapillaryFamilyPhysicalGradient

/-! Uniform bounds for the actual intrinsic energy representatives of the
smooth zero-viscosity family on a prepared two-ended cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JSPPenrose.ChartComparison
open Set Filter MeasureTheory Manifold FixedProfileJet OuterAtlas ManifoldMixedGraph IntrinsicH1
open scoped Topology Manifold ContDiff RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance prescriptionEnergyMeas : MeasurableSpace M := borel M
local instance prescriptionEnergyBorel : BorelSpace M := ⟨rfl⟩

theorem prepared_zero_prescription_energy_family (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ E : Set M, IsCompact E ∧ D ⊆ E ∧
    ∃ d : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d ∧ (∀ x, x ∈ frontier D ↔ d x = 0) ∧
    ∀ (n τ V G : ℝ) (hn : 4 ≤ n), 0 < τ → 0 ≤ V → 0 ≤ G → ∃ A ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ Z), (∀ x ∈ D, |Z x| ≤ V) →
      (∀ x ∈ E, data.tangentNorm x (data.gradient Z x) ≤ G) →
      ∃ u : IntrinsicH1 data (interior D) hc, (∀ᵐ x ∂data.volume, |valueMap data hc u x| ≤ A) ∧
        (∀ᵐ x ∂data.volume, gradientMagnitude data hc u x ≤ L) ∧
        (∀ᵐ x ∂data.volume.restrict (interior D), |valueMap data hc u x| ≤ K*d x) ∧
        ∀ v, profileFluxFunctional data hc n (by linarith only [hn]) Z hZ.continuous u v +
          τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
          inner ℝ (profileSource data hc n (by linarith only [hn]) Z hZ u) (valueMap data hc v) := by
  intro D
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial
    geometry.first_exterior geometry.second_exterior
  let : SecondCountableTopology M := second_countable_of_two_end_cut c b R T compact
  obtain ⟨hc,solver⟩ := prepared_zero_viscosity_classical_first seed data c b r₁ r₂ rate geometry R T
    hR hT largeR largeT
  obtain ⟨E,hE,insideE,family⟩ := prepared_capillary_family_uniform_physical_gradient seed data c b
    r₁ r₂ rate geometry R T hR hT largeR largeT
  have core := geometry.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT))
  have unique := uniqueMDiffOn_twoEndTruncation c b geometry.disjoint R T hR hT core
  have inside : closure (interior D) ⊆ D := closure_minimal interior_subset compact.isClosed
  obtain ⟨d,hd,_,edge,collar⟩ := prepared_classical_first_family_growth seed data c b
    r₁ r₂ rate geometry R T hR hT largeR largeT
  refine ⟨hc,E,hE,insideE,d,hd,edge,?_⟩
  intro n τ V G hn hτ hV hG
  have npos : 0 < n := by linarith only [hn]
  obtain ⟨L,hL,estimate⟩ := family n τ V G hn hτ hV hG
  obtain ⟨C,hC,sourceBound⟩ := exists_uniform_profileSourceWithin_ae_bound data hc D unique inside n npos G hG
  obtain ⟨K,hK,barrier⟩ := collar n τ V G hn hτ hG
  refine ⟨C/τ,div_nonneg hC hτ.le,L,hL,K,hK.le,?_⟩
  intro Z hZ vals grads
  have one : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z := hZ.of_le (by simp)
  obtain ⟨_,_,u,F,weak,rep,cont,reg,eq,off,_⟩ := solver Z hZ n τ hn hτ
  obtain ⟨H,_,_,_,_,slopes,only⟩ := estimate Z hZ vals grads 0 le_rfl
  have same := only F cont off eq
  subst H
  have boundOnD (x : M) (hx : x ∈ D) : data.tangentNorm x (data.gradientWithin D Z x) ≤ G := by
    rw [data.gradientWithin_eq_gradient_of_uniqueMDiffAt (unique x hx)
      (one.contMDiffAt.mdifferentiableAt (by norm_num))]
    exact grads x (insideE hx)
  have heb := sourceBound Z one.contMDiffOn boundOnD u
  have growth := barrier Z F hZ vals boundOnD cont off eq
  have boundary : ∀ᵐ x ∂data.volume.restrict (interior D), |valueMap data hc u x| ≤ K*d x := by
    filter_upwards [rep, ae_restrict_mem isOpen_interior.measurableSet] with x same hx
    rw [← same]
    exact growth x (interior_subset hx)
  rw [profileSourceWithin_eq_profileSource data hc D unique inside n npos Z one.contMDiffOn hZ] at heb
  refine ⟨u,?_,gradientMagnitude_le_on_cut data isOpen_interior hc u F (reg.of_le (by norm_num)) rep
    (fun x _ => geometry.interior x) L hL slopes,boundary,weak⟩
  apply profile_weak_abs_value_le data hc n npos Z hZ.continuous 0 τ C le_rfl hτ hC u _ heb
  intro v
  simpa only [zero_mul,add_zero] using weak v

end JSPPenrose.ChartComparison
