import JSPPenrose.PreparedSmoothCapillaryGradient
import JSPPenrose.PreparedCutGradientMagnitude
import JSPPenrose.IntrinsicProfileZeroViscosity
import CompactCutRellich

/-! Vanishing viscosity for the prescribed first equation on a fixed prepared cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ChartComparison
open Filter MeasureTheory Set Manifold FixedProfileJet OuterAtlas ManifoldMixedGraph IntrinsicH1
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance vanishingCutMeasurableSpace : MeasurableSpace M := borel M
local instance vanishingCutBorelSpace : BorelSpace M := ⟨rfl⟩

theorem prepared_first_zero_viscosity_solution (seed data : SmoothInitialData M)
    (c b : SmoothCoordinateChart M) (r₁ r₂ rate : ℝ)
    (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)),
    ∀ (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ Z) (n τ : ℝ) (hn : 4 ≤ n), 0 < τ →
    ∃ A ≥ (0 : ℝ), ∃ G ≥ (0 : ℝ), ∀ ν : ℕ → ℝ, (∀ j, 0 < ν j) → Tendsto ν atTop (𝓝 0) →
    ∃ u : ℕ → IntrinsicH1 data (interior D) hc,
      (∀ j v, profileFluxFunctional data hc n (by linarith only [hn]) Z hZ.continuous (u j) v +
        ν j * dirichletForm data hc (u j) v + τ * inner ℝ (valueMap data hc (u j)) (valueMap data hc v) =
          inner ℝ (profileSource data hc n (by linarith only [hn]) Z hZ (u j)) (valueMap data hc v)) ∧
    ∃ indices : ℕ → ℕ, StrictMono indices ∧ ∃ F : IntrinsicH1 data (interior D) hc,
      Tendsto (u ∘ indices) atTop (𝓝 F) ∧
      (∀ᵐ p ∂data.volume, |valueMap data hc F p| ≤ A) ∧
      (∀ᵐ p ∂data.volume, gradientMagnitude data hc F p ≤ G) ∧
      ∀ v, profileFluxFunctional data hc n (by linarith only [hn]) Z hZ.continuous F v +
        τ * inner ℝ (valueMap data hc F) (valueMap data hc v) =
          inner ℝ (profileSource data hc n (by linarith only [hn]) Z hZ F) (valueMap data hc v) := by
  classical
  intro D
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial
    geometry.first_exterior geometry.second_exterior
  let : SecondCountableTopology M := second_countable_of_two_end_cut c b R T compact
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨hc,unique,inside,solutions⟩ := prepared_smooth_first_physical_gradient seed data c b
    r₁ r₂ rate geometry R T hR hT largeR largeT
  refine ⟨hc,?_⟩
  intro Z hZ n τ hn hτ
  have one : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z := hZ.of_le (by simp)
  have npos : 0 < n := by linarith only [hn]
  obtain ⟨C,hC,sourceBound⟩ := exists_profileSourceWithin_ae_bound data hc D unique inside
    n npos Z one.contMDiffOn
  obtain ⟨G,hG,solve⟩ := solutions Z hZ n τ hn hτ
  refine ⟨C/τ, div_nonneg hC hτ.le, G, hG, ?_⟩
  intro ν hν hlim
  choose u F weak rep cont reg pointEq outside slope using fun j => solve (ν j) (hν j)
  have uniformHeight (j : ℕ) := profile_weak_abs_value_le data hc n npos Z hZ.continuous
    (ν j) τ C (hν j).le hτ hC (u j) _ (sourceBound (u j)) (weak j)
  have uniformSlope (j : ℕ) := gradientMagnitude_le_on_cut data isOpen_interior
    hc (u j) (F j) ((reg j).of_le (by norm_num)) (rep j) (fun p _ => geometry.interior p) G hG (slope j)
  have geometric (j : ℕ) (v : IntrinsicH1 data (interior D) hc) :
      profileFluxFunctional data hc n npos Z hZ.continuous (u j) v +
        ν j * dirichletForm data hc (u j) v + τ * inner ℝ (valueMap data hc (u j)) (valueMap data hc v) =
          inner ℝ (profileSource data hc n npos Z hZ (u j)) (valueMap data hc v) := by
    rw [← profileSourceWithin_eq_profileSource data hc D unique inside n npos Z one.contMDiffOn hZ]
    exact weak j v
  exact ⟨u,geometric,exists_strong_profile_zero_viscosity_limit data hc (compact_cut_value_map data _ hc) n hn Z hZ
    τ hτ (C/τ) G (div_nonneg hC hτ.le) hG ν hlim u uniformHeight uniformSlope geometric⟩

end JSPPenrose.ChartComparison
