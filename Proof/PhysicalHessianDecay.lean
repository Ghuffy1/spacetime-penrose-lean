module

public import PhysicalAffineDecay
public import IntrinsicMorrey

/-! A uniform intrinsic Hessian bound at every subscale of one nonzero affine ball. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter MeasureTheory Metric Set SmoothCoordinateChart FixedProfileJet CoupledWarp CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Physical coefficient and forcing bounds at one point of the first trace equation. -/
def chartTraceBoundsAt (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (scale floor ceiling matrixBound e h a τ : ℝ) (hs : 0 < scale)
    (Z f : SpatialPoint → ℝ) (K : TensorField) (y : SpatialPoint) : Prop :=
  ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹ - 1‖ ≤ e ∧
  (∀ i, (c.metricInCoordinates data y)⁻¹ i i ≤ matrixBound) ∧
  floor ≤ c.profileHeightInChart data scale hs Z f y ∧ Z y ≤ ceiling ∧
  (∀ i j, |K y i j| ≤ h) ∧ |τ*f y| ≤ h ∧
  (∀ k i j, |coordinateChristoffel (c.metricInCoordinates data) y k i j| ≤ h) ∧
  ChartTraceEquation c data scale τ a hs Z f K y

theorem affine_error_le_power {r R θ L σ tol β α ρ : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R) (hρ : 0 < ρ)
    (hθ : 0 ≤ θ) (hθL : θ ≤ L*R^α) (hσ : 0 ≤ σ) (hσt : σ ≤ tol) (hαβ : α ≤ β) :
    θ*(σ*R/ρ^(1+β)*(r/R)^(1+β)) ≤ L*tol/ρ^(1+β)*r^(1+α) := by
  have hpow : (r/R)^(1+β) ≤ (r/R)^(1+α) :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hr hR) ((div_le_one hR).mpr hrR) (by linarith)
  calc
    _ ≤ (L*R^α)*(tol*R/ρ^(1+β)*(r/R)^(1+α)) :=
      mul_le_mul hθL (mul_le_mul
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hσt hR.le) (by positivity))
        hpow (by positivity) (by have := hσ.trans hσt; positivity))
        (by positivity) (hθ.trans hθL)
    _ = _ := by
      rw [Real.div_rpow hr.le hR.le,Real.rpow_add hR 1 α,Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hR α).ne']

/-- Uniform estimates on the physical squared Hessian and its Newtonian
potential. The initial error and slope approximation are given on one ball.
All constants precede the solution, the starting radius and the gradient unit. -/
theorem physical_hessian_and_potential_from_one_ball
    (scale floor ceiling matrixBound H h L : ℝ) (hs : 0 < scale) (hM : 0 ≤ matrixBound)
    (hH : 0 ≤ H) (hh : 0 ≤ h) (hL : 0 ≤ L) :
    ∃ β > (0:ℝ), β < 1 ∧ ∃ tol > (0:ℝ),
    ∀ α, 0 < α → α ≤ β → ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (V : Set SpatialPoint), IsCompact V → V ⊆ c.chart.target →
    ∃ distortion > (0:ℝ), ∃ C ≥ (0:ℝ), ∃ P ≥ (0:ℝ),
    ∀ (Z : SpatialPoint → ℝ) (F : M → ℝ) (K : TensorField) (a τ : ℝ) (U : Set SpatialPoint)
      (center : SpatialPoint) (R θ σ : ℝ) (p₀ : SpatialPoint →L[ℝ] ℝ) (b₀ : ℝ),
      let f := F ∘ c.chart.symm
      IsOpen U → U ⊆ c.chart.target → closedBall center R ⊆ U → closedBall center R ⊆ V →
      ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U → 0 < R → R ≤ 2 → 0 < θ → θ ≤ L*R^α →
      θ*(5/8) ≤ ‖p₀‖ → 0 < σ → σ ≤ tol → |a| ≤ 1 → R*h ≤ θ*(σ*H) →
      (∀ y ∈ closedBall center R, chartTraceBoundsAt c data scale floor ceiling matrixBound
        distortion h a τ hs Z f K y ∧ ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y) ∧
        |f y-(p₀ (y-center)+b₀)| ≤ θ*(R*σ)) →
      let μ := volume.withDensity (fun y => ENNReal.ofReal (c.volumeDensity data y *
        data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)))
      ∀ r, 0 < r → 2*r ≤ R → μ (closedBall center r) ≤ ENNReal.ofReal (C*r^(1+2*α)) ∧
        (∫⁻ y in ball center r, ENNReal.ofReal ((dist center y)⁻¹) ∂μ) ≤ ENNReal.ofReal (P*r^(2*α)) := by
  obtain ⟨β,hβ,hβ1,ρ,hρ,hρ16,t,ht,decay⟩ :=
    physical_affine_decay_from_one_ball (M:=M) scale floor ceiling matrixBound H hs hM hH
  refine ⟨β,hβ,hβ1,t,ht,?_⟩
  intro α hα hαβ c data V hV hVt
  let B := L*t/ρ^(1+β)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨e,he,E,hE,energy⟩ := chart_intrinsic_hessian_morrey scale floor ceiling matrixBound α B h
    hs hM (hαβ.trans hβ1.le) hB hh c data V hV hVt
  have hden : 0 < 1-(1/2:ℝ)^(2*α) := sub_pos.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))
  refine ⟨min e t,lt_min he ht,E,hE,2*E/(1-(1/2:ℝ)^(2*α)),div_nonneg (by positivity) hden.le,?_⟩
  intro Z F K a τ U center R θ σ p₀ b₀ f hU htarget hOU hOV hZ hf hR hR₂ hθ hθL hp₀ hσ hσt ha hload hg μ
  have hall := decay c data Z f K a τ h U center R θ σ p₀ b₀ hU htarget hOU hZ hf hR hθ hp₀
    hσ hσt ha hh hload (by
      intro y hy
      obtain ⟨⟨hm,hd,hfl,hce,hK,hcap,hΓ,htrace⟩,_,hflat⟩ := hg y hy
      exact ⟨hm.trans (min_le_right _ _),hd,hfl,hce,hK,hcap,hΓ,htrace,hflat⟩)
  have hm (r : ℝ) (hr : 0 < r) (hrR : r ≤ R/2) :
      μ (closedBall center r) ≤ ENNReal.ofReal (E*r^(1+2*α)) := by
    have h2 : 2*r ≤ R := by linarith
    have h2r : 0 < 2*r := by positivity
    have hsub : closedBall center (2*r) ⊆ closedBall center R := closedBall_subset_closedBall h2
    obtain ⟨p,b,_,hclose⟩ := hall (2*r) h2r h2
    rw [show μ = volume.withDensity _ by rfl, withDensity_apply _ isClosed_closedBall.measurableSet]
    apply energy Z F K a τ U center r p (b-p center) hU htarget (hsub.trans hOU) (hsub.trans hOV)
      hr (by linarith) ha hZ hf
    intro y hy
    obtain ⟨⟨hm,hd,hfl,hce,hK,hcap,hΓ,htrace⟩,hF,_⟩ := hg y (hsub hy)
    refine ⟨hm.trans (min_le_left _ _),hd,hfl,hce,hK,hcap,hΓ,htrace,?_,hF⟩
    rw [show p y+(b-p center) = p (y-center)+b by rw [map_sub]; ring]
    exact (hclose y hy).trans (affine_error_le_power h2r hR h2 hρ hθ.le hθL hσ.le hσt hαβ)
  intro r hr hrR
  have hRr : r ≤ R/2 := by linarith
  refine ⟨hm r hr hRr,?_⟩
  have h := newtonian_potential_le_of_morrey_radius μ center (R/2) E (2*α)
    (half_pos hR) hE (by positivity) hm hr hRr
  convert h using 2
  ring

end JSPPenrose.FixedAxisFreezing
