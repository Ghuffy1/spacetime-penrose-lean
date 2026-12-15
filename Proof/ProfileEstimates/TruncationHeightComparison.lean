module

public import ProfileEstimates.ClassicalTruncationHeight
public import ProfileEstimates.TruncationHeightBoundary

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open SmoothCoordinateChart CoupledWarp Set Matrix Manifold Filter
open scoped Topology Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- For the actual one-sided height on a sufficiently large classical truncation,
strictness of the closed floor reduces exactly to strictness on the physical
face. A uniform half-floor bound there gives a common gap on the closed region. -/
theorem reduce_closed_floor_to_physical_boundary (e : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : e.HasRequiredDecay data) (hcore : e.compactSet.Nonempty)
    (S : Set M) (hS : IsCompact S) (hK : ∀ z ∉ S, data.secondFundamentalForm z = 0)
    (β : ℝ) (hβ : 0 < β) (hβ₁ : β < 1) (ρ P₀ P₁ : M → ℝ)
    (hρ : Continuous ρ) (hP₀ : Continuous P₀) (hP₁ : Continuous P₁)
    (h₀ : ∀ z, 0 < P₀ z) (h₁ : ∀ z, 0 < P₁ z)
    (hsource : ∃ A ≥ (0:ℝ), ∀ z, ρ z ≤ A*P₀ z)
    (hweight : ∃ L > (0:ℝ), ∃ r > (0:ℝ), ∀ y : SpatialPoint, r < ‖y‖ →
      L*‖y‖^(-2*β) ≤ P₁ (e.chart.symm y)) :
    ∃ k > (0:ℝ), ∀ (scale ε : ℝ) (hs : 0 < scale), 0 < ε →
    ∀ penalty : ℝ → ℝ, Continuous penalty → penalty 0 = 1 →
    ∃ lower ∈ Ioo (-ε) 0, ∀ τ > (0:ℝ), ∀ᶠ R : ℝ in atTop, let D := (e.outerTail R)ᶜ
      ∀ (s δ : ℝ), 0 ≤ s → s < 4 → δ ≤ 1/8 →
      ∀ F Z : M → ℝ, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D →
      (∀ z ∈ D, z ∉ interior D ∩ (𝓡∂ 3).interior M → F z = 0) →
      (∀ x : SpatialPoint, ‖x‖ = R → Z (e.chart.symm x) = 0) →
      let d := ProfileHomotopy.dataAt data s
      EqOn (intrinsicFirstTrace d F Z 1 scale hs) (fun z => τ*F z) (interior D) →
      InteriorScalarBalance D d F Z scale s δ τ ε (2*(k*(1+scale))) hs ρ P₀ P₁ penalty →
      let H := truncationHeight data D F Z scale hs
      (∀ z ∈ D, -ε ≤ H z) →
      ((∀ z ∈ D, -ε < H z) ↔ ∀ z ∈ D ∩ (𝓡∂ 3).boundary M, -ε < H z) ∧
      ((∀ z ∈ D ∩ (𝓡∂ 3).boundary M, -ε/2 ≤ H z) → ∀ z ∈ D, lower ≤ H z) := by
  obtain ⟨R₀,_,k,hk,hmain⟩ := classical_truncation_height e data hdecay hcore S hS hK β hβ hβ₁ ρ P₀ P₁
    hρ hP₀ hP₁ h₀ h₁ hsource hweight
  obtain ⟨C,_,houter⟩ := eventually_intrinsic_truncation_outer_height e data hdecay hcore S hS hK
  obtain ⟨r,hr,hcores⟩ := e.exists_radius_core_subset_interior_compl_outerTail data hdecay
  refine ⟨k,hk,?_⟩
  intro scale ε hs hε penalty hp hp₀
  obtain ⟨lower,hl,he⟩ := hmain scale ε hs hε penalty hp hp₀
  refine ⟨lower,hl,?_⟩
  intro τ hτ
  filter_upwards [eventually_ge_atTop R₀,eventually_ge_atTop r,houter scale ε τ hs hε hτ] with R hR hrR ho
  intro D s δ hs₀ hs₄ hδ F Z hF hZ hd hzero d htrace hw H hf
  have hcoreR := hcores R hrR
  have hlarge := hr.trans_le hrR
  have hF₁ := hF.of_le (show (1:ℕ∞ω) ≤ 2 by norm_num)
  have hcont := truncationHeight_continuousOn data D F Z scale hs (e.uniqueMDiffOn_compl_outerTail hlarge hcoreR) hF₁ hZ.continuousOn
  let a := ProfileHomotopy.tensorFactor s
  have ha : |a| ≤ 1 := by
    rw [abs_of_nonneg (ProfileHomotopy.tensorFactor_nonneg s)]
    exact ProfileHomotopy.tensorFactor_le_one s
  have hfirst := solves_first_trace_of_prepared_intrinsic_equation D data F Z a scale τ hs hF htrace
  have hsp (z : M) (hz : z ∈ e.chart.source) (hn : ‖e.chart z‖ = R) : -ε/2 < H z := by
    have hh := (ho F Z a ha hF₁ hd hfirst (e.chart z) hn (hzero _ hn)).2.1
    change -ε/2 < truncationHeight data D F Z scale hs (e.chart.symm (e.chart z)) at hh
    simpa only [e.chart.left_inv hz] using hh
  have hmatch (z : M) (hz : z ∈ interior D ∩ (𝓡∂ 3).interior M) :=
    truncationHeight_eq_interior data D F Z scale hs hz.1
  obtain ⟨hstrict,hband⟩ := he R hR s δ τ hs₀ hs₄ hδ hτ F Z hF hZ hd htrace hw
  have hi := hstrict (fun z hz => le_trans (hf z (interior_subset hz.1)) (hmatch z hz).le)
  constructor
  · refine ⟨fun hh z hz => hh z hz.1,?_⟩
    intro hb z hz
    rcases (e.mem_compl_outerTail_iff_interior_or_sphere hlarge.le hcoreR z).mp hz with hInt | ⟨hsrc,hn⟩
    · by_cases hzi : z ∈ (𝓡∂ 3).interior M
      · exact (hi z ⟨hInt,hzi⟩).trans_le (hmatch z ⟨hInt,hzi⟩).ge
      · exact hb z ⟨hz,by rwa [← ModelWithCorners.compl_interior]⟩
    · linarith only [hε,hsp z hsrc hn]
  · intro hb
    apply hband H hcont hmatch hf
    intro z hz hn
    rcases (e.mem_compl_outerTail_iff_interior_or_sphere hlarge.le hcoreR z).mp hz with hInt | ⟨hsrc,hsp'⟩
    · exact hb z ⟨hz,by rw [← ModelWithCorners.compl_interior]; exact fun hzi => hn ⟨hInt,hzi⟩⟩
    · exact (hsp z hsrc hsp').le

end JSPPenrose.FixedProfileJet
