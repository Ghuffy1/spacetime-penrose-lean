module

public import ProfileEstimates.UniformInteriorPenalty
public import ProfileEstimates.UniformHeightBand

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open SmoothCoordinateChart CoupledWarp ClosedFloorEstimates Set Matrix Manifold
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- A single choice of penalty for the classical first and weak second equations
on the canonical one-ended truncations excludes every interior floor contact.
A uniform gap on the boundary gives a uniform gap on the entire carrier. -/
theorem classical_truncation_height (e : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : e.HasRequiredDecay data) (hcore : e.compactSet.Nonempty)
    (S : Set M) (hS : IsCompact S) (hK : ∀ z ∉ S, data.secondFundamentalForm z = 0)
    (β : ℝ) (hβ : 0 < β) (hβ₁ : β < 1) (ρ P₀ P₁ : M → ℝ)
    (hρ : Continuous ρ) (hP₀ : Continuous P₀) (hP₁ : Continuous P₁)
    (h₀ : ∀ z, 0 < P₀ z) (h₁ : ∀ z, 0 < P₁ z)
    (hsource : ∃ A ≥ (0:ℝ), ∀ z, ρ z ≤ A*P₀ z)
    (hweight : ∃ L > (0:ℝ), ∃ r > (0:ℝ), ∀ y : SpatialPoint, r < ‖y‖ →
      L*‖y‖^(-2*β) ≤ P₁ (e.chart.symm y)) :
    ∃ R₀ > (0:ℝ), ∃ k > (0:ℝ), ∀ (scale ε : ℝ) (hs : 0 < scale), 0 < ε →
    ∀ penalty : ℝ → ℝ, Continuous penalty → penalty 0 = 1 →
    ∃ lower ∈ Ioo (-ε) 0, ∀ R ≥ R₀, let D := (e.outerTail R)ᶜ
      ∀ (s δ τ : ℝ), 0 ≤ s → s < 4 → δ ≤ 1/8 → 0 < τ →
      ∀ F Z : M → ℝ, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D →
      (∀ z ∈ D, z ∉ interior D ∩ (𝓡∂ 3).interior M → F z = 0) →
      let d := ProfileHomotopy.dataAt data s
      EqOn (intrinsicFirstTrace d F Z 1 scale hs) (fun z => τ*F z) (interior D) →
      InteriorScalarBalance D d F Z scale s δ τ ε (2*(k*(1+scale))) hs ρ P₀ P₁ penalty →
      let I := interior D ∩ (𝓡∂ 3).interior M
      let t := fun z => profileHeight (V := ℝ) scale hs (Z z,data.tangentNorm z (data.gradient F z))
      ((∀ z ∈ I, -ε ≤ t z) → ∀ z ∈ I, -ε < t z) ∧
      (∀ H : M → ℝ, ContinuousOn H D → (∀ z ∈ I, H z = t z) →
        (∀ z ∈ D, -ε ≤ H z) → (∀ z ∈ D, z ∉ I → -ε/2 ≤ H z) → ∀ z ∈ D, lower ≤ H z) := by
  obtain ⟨R₀,hR₀,k,hk,n,_,hbounds⟩ := exists_uniform_normal_interior_penalty e data hdecay hcore S hS hK β hβ hβ₁
    ρ P₀ P₁ hP₀ hP₁ h₀ h₁ hsource hweight
  refine ⟨max R₀ e.radius,hR₀.trans_le (le_max_left _ _),k,hk,?_⟩
  intro scale ε hs hε penalty hp hp₀
  obtain ⟨lower,hl,hband⟩ := uniform_height_band_from_boundary (M := M) scale ε hs hε penalty hp hp₀
  refine ⟨lower,hl,?_⟩
  intro R hR D s δ τ hs₀ hs₄ hδ hτ F Z hF hZ hDir d htrace hw I t
  have hc := e.isCompact_compl_outerTail data hdecay hcore ((le_max_right _ _).trans hR)
  let a := ProfileHomotopy.tensorFactor s
  have ha : |a| ≤ 1 := by
    rw [abs_of_nonneg (ProfileHomotopy.tensorFactor_nonneg s)]
    exact ProfileHomotopy.tensorFactor_le_one s
  have hfirst := solves_first_trace_of_prepared_intrinsic_equation D data F Z a scale τ hs hF htrace
  have hmargins (c : SmoothCoordinateChart M) (x : SpatialPoint) (hx : x ∈ c.chart.target)
      (hz : c.chart.symm x ∈ D) (hg : c.metricInCoordinates data x = 1)
      (hgn : fderiv ℝ (c.metricInCoordinates data) x = 0) :
      ∃ N : ℝ, (∀ i j l, |partialDerivative i (fun y => c.tensorInCoordinates d y j l) x| ≤ N) ∧
      ρ (c.chart.symm x)+(27+2*scale)*tensorNormSq 1 (c.tensorInCoordinates d x)+6*N <
        (k*(1+scale))*P₀ (c.chart.symm x) ∧
      scale*(τ*F (c.chart.symm x))^2/8-coordinateRicci (c.metricInCoordinates data) x 0 0 ≤
        (k*(1+scale))*P₁ (c.chart.symm x) := by
    refine ⟨n*P₀ (c.chart.symm x),?_⟩
    rw [show c.tensorInCoordinates d = _ from coordinate_tensor_of_homotopy data s c]
    exact hbounds R ((le_max_left _ _).trans hR) scale τ a a scale hs hτ ha ha hs.le F Z hF.continuousOn hDir
      hfirst c x hx hz hg hgn
  have hsize : 0 ≤ k*(1+scale) := by positivity
  constructor
  · intro hfloor z hz
    apply strict_intrinsic_height_on_homotopy D data F Z scale s δ τ ε _ hs hs₀ hs₄ hδ hτ hc hF hZ hDir
      ρ P₀ P₁ penalty hρ hP₀ hP₁ hp hp₀ htrace hw hfloor z hz
    intro c x hx hcenter hg hgn
    obtain ⟨N,hN,hcharge,hcurv⟩ := hmargins c x hx (hcenter ▸ interior_subset hz.1) hg hgn
    rw [hcenter] at hcharge hcurv
    have hps := (profileSlope_bounds hs.le (-ε)).2
    have hnorm : 0 ≤ tensorNormSq 1 (c.tensorInCoordinates d x) := by rw [tensorNormSq_one]; positivity
    refine ⟨N,hN,?_,?_⟩
    · nlinarith only [hcharge,mul_le_mul_of_nonneg_right hps hnorm,mul_nonneg hsize (h₀ z).le]
    · nlinarith only [hcurv,mul_le_mul_of_nonneg_right hps (sq_nonneg (τ*F z)),mul_nonneg hsize (h₁ z).le]
  · intro H hH hmatch hf hb
    exact hband D data F Z H s δ τ (k*(1+scale)) hs₀ hs₄ hδ hτ hsize hc hF hZ hDir
      ρ P₀ P₁ hρ hP₀ hP₁ (fun z _ => ⟨(h₀ z).le,(h₁ z).le⟩) htrace hw hH hmatch hf hb hmargins

end JSPPenrose.FixedProfileJet
