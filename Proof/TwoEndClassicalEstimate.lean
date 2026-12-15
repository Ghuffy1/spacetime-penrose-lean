module

public import TwoEndGradient
public import ProfileEstimates.TruncationHeightBoundary

/-! The compact two-ended estimate from the actual height, value data and both equations. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.FixedAxisFreezing
open Set Manifold SmoothCoordinateChart FixedProfileJet OuterAtlas CoupledWarp
open scoped Topology Manifold ContDiff
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

theorem physical_height_le_value (scale : ℝ) (hs : 0<scale) (z v : ℝ) :
    profileHeight scale hs (z,v) ≤ z := by
  let t := profileHeight scale hs (z,v)
  have he := profileHeight_equation scale hs (z,v)
  change t + Real.log (1+profileLapse scale t ^ 2 * ‖v‖ ^ 2)/8=z at he
  have hl := Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg (sq_nonneg (profileLapse scale t)) (sq_nonneg ‖v‖)))
  change t≤z
  linarith

omit [T2Space M] in
private theorem compact_capillary_budget (data : SmoothInitialData M) (D : Set M) (hc : IsCompact D) :
    ∃ C≥(0:ℝ), ∀ p∈D, |data.intrinsicTrace data.secondFundamentalForm p|≤C := by
  have h : Continuous (data.intrinsicTrace data.secondFundamentalForm) := continuous_iff_continuousAt.mpr
    (fun _ => (data.intrinsicTrace_smoothAt data.tensor_smooth.contMDiffAt).continuousAt)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn h.continuousOn
  exact ⟨max 0 C,le_max_left _ _,fun p hp => (hC p hp).trans (le_max_right _ _)⟩

/-- At fixed truncation, scale and capillarity, the first trace equation and its
zero boundary values give the capillary budget. The lower height and upper
scalar bounds then give one value and derivative bound before the fields and
both homotopy parameters. Derivatives at the two true spheres are one-sided. -/
theorem two_end_C1_solution_estimate (data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (hdis : Disjoint c.chart.source b.chart.source) (R T : ℝ) (hR : 0<R) (hT : 0<T)
    (hcSrc : c.chart.source ⊆ (𝓡∂ 3).interior M) (hbSrc : b.chart.source ⊆ (𝓡∂ 3).interior M)
    (scale floor ceiling δ τ ε size : ℝ) (hs : 0<scale) (hτ : 0<τ)
    (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ)
    (hρ : Continuous ρ) (h₀ : Continuous P₀) (h₁ : Continuous P₁) (hp : Continuous penalty) :
    let D := twoEndTruncation c b R T
    IsCompact D → (c.chart.source ∪ b.chart.source)ᶜ ⊆ interior D → (D ⊆ (𝓡∂ 3).interior M) →
    ∃ C≥(0:ℝ), ∀ (t : ℝ) (F Z : M → ℝ) (a s : ℝ),
      let d := ProfileHomotopy.dataAt data t
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D →
      (∀ q∈D \ interior D, F q=0 ∧ Z q=0) → |a|≤1 → s∈Icc 0 4 →
      SolvesFirstTrace D d F Z a scale τ hs →
      InteriorScalarBalance D d F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
      (∀ q∈D, floor≤truncationHeight data D F Z scale hs q) → (∀ q∈D, Z q≤ceiling) →
      ∀ q∈D, |Z q|≤C ∧ data.tangentNorm q (data.gradientWithin D Z q) ≤ C := by
  intro D hD hcore hint
  obtain ⟨cap,hcap,htrace⟩ := compact_capillary_budget data D hD
  obtain ⟨G,hG,hderiv⟩ := two_end_C1_derivative_bound data c b hdis R T hR hT hcSrc hbSrc
    scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty hρ h₀ h₁ hp hD hcore hint
  let C := max G (max |floor| |ceiling|)
  refine ⟨C,hG.trans (le_max_left _ _),?_⟩
  intro t F Z a s d hF hZ hz ha hpar hfirst hsecond hfloor hceil
  have hfirstBase := first_trace_on_tensor_path D data F Z t a scale τ hs hfirst
  have hfac : |a * ProfileHomotopy.tensorFactor t|≤1 := by
    rw [abs_mul,abs_of_nonneg (ProfileHomotopy.tensorFactor_nonneg _)]
    exact (mul_le_mul ha (ProfileHomotopy.tensorFactor_le_one _) (ProfileHomotopy.tensorFactor_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hzero (q : M) (hq : q∈D) (hout : q∉interior D ∩ (𝓡∂ 3).interior M) : F q=0 :=
    (hz q ⟨hq,fun hi => hout ⟨hi,hint hq⟩⟩).1
  have hpair : C1InteriorTracePair D d scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty F Z a s := by
    refine ⟨fun q hq => (hF q (interior_subset hq.1)).contMDiffAt (mem_interior_iff_mem_nhds.mp hq.1),
      fun q hq => (hZ q (interior_subset hq.1)).contMDiffAt (mem_interior_iff_mem_nhds.mp hq.1),
      ha,hpar,hfirst,hsecond,?_,fun q hq => hceil q (interior_subset hq.1),?_⟩
    · intro q hq
      exact (hfloor q (interior_subset hq.1)).trans_eq (truncationHeight_eq_interior data D F Z scale hs hq.1)
    · intro q hq
      have hb := classical_capillary_bound D data F Z (a*ProfileHomotopy.tensorFactor t) scale τ cap
        hs hτ hcap htrace hD hF.continuousOn hzero hfirstBase q (interior_subset hq.1)
      exact hb.trans ((mul_le_mul_of_nonneg_right hfac hcap).trans_eq (one_mul _))
  intro q hq
  have hl := (hfloor q hq).trans (physical_height_le_value scale hs (Z q)
    (data.tangentNorm q (truncationGradient data D F q)))
  have hval : |Z q| ≤ max |floor| |ceiling| := by
    apply abs_le.mpr
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le floor).trans hl),
      (hceil q hq).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  exact ⟨hval.trans (le_max_right _ _),(hderiv t F Z a s hpair hF hZ hz q hq).trans (le_max_left _ _)⟩

/-- Classical specialization of the within-gradient estimate. -/
theorem two_end_classical_estimate (data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (hdis : Disjoint c.chart.source b.chart.source) (R T : ℝ) (hR : 0<R) (hT : 0<T)
    (hcSrc : c.chart.source ⊆ (𝓡∂ 3).interior M) (hbSrc : b.chart.source ⊆ (𝓡∂ 3).interior M)
    (scale floor ceiling δ τ ε size : ℝ) (hs : 0<scale) (hτ : 0<τ)
    (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ)
    (hρ : Continuous ρ) (h₀ : Continuous P₀) (h₁ : Continuous P₁) (hp : Continuous penalty) :
    let D := twoEndTruncation c b R T
    IsCompact D → (c.chart.source ∪ b.chart.source)ᶜ ⊆ interior D → (D ⊆ (𝓡∂ 3).interior M) →
    ∃ C≥(0:ℝ), ∀ (t : ℝ) (F Z : M → ℝ) (a s : ℝ),
      let d := ProfileHomotopy.dataAt data t
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 Z D →
      (∀ q∈D \ interior D, F q=0 ∧ Z q=0) → |a|≤1 → s∈Icc 0 4 →
      SolvesFirstTrace D d F Z a scale τ hs →
      InteriorScalarBalance D d F Z scale s δ τ ε size hs ρ P₀ P₁ penalty →
      (∀ q∈D, floor≤truncationHeight data D F Z scale hs q) → (∀ q∈D, Z q≤ceiling) →
      ∀ q∈D, |Z q|≤C ∧ data.tangentNorm q (data.gradientWithin D Z q) ≤ C := by
  intro D hD hcore hint
  obtain ⟨C,hC,he⟩ := two_end_C1_solution_estimate data c b hdis R T hR hT hcSrc hbSrc
    scale floor ceiling δ τ ε size hs hτ ρ P₀ P₁ penalty hρ h₀ h₁ hp hD hcore hint
  refine ⟨C,hC,?_⟩
  intro t F Z a s d hF hZ
  exact he t F Z a s hF (hZ.of_le (by norm_num))

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.two_end_classical_estimate
#print axioms JSPPenrose.FixedAxisFreezing.two_end_C1_solution_estimate
