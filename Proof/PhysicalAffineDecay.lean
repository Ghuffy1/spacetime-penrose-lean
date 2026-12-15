module

public import AxialAffineDecay
public import ChartMorrey
import all Freezing.FromValues

/-! Interior multiscale estimates for the first geometric trace equation. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter MeasureTheory Metric Set SmoothCoordinateChart FixedProfileJet CoupledWarp CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- An initial nonzero affine approximation improves at all smaller radii for
the first trace equation. The force is controlled by the extrinsic data, the
capillary term, and the coordinate connection, measured once on the initial
ball. The estimate allows an arbitrary positive gradient unit. -/
theorem physical_affine_decay_from_one_ball
    (scale floor ceiling matrixBound H : ℝ) (hs : 0 < scale) (hM : 0 ≤ matrixBound) (hH : 0 ≤ H) :
    ∃ β > (0:ℝ), β < 1 ∧ ∃ ρ > (0:ℝ), ρ < 1/16 ∧ ∃ tol > (0:ℝ),
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (Z f : SpatialPoint → ℝ)
      (K : TensorField) (a τ h : ℝ) (U : Set SpatialPoint) (center : SpatialPoint)
      (R θ σ : ℝ) (p₀ : SpatialPoint →L[ℝ] ℝ) (b₀ : ℝ),
      IsOpen U → U ⊆ c.chart.target → closedBall center R ⊆ U →
      ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U → 0 < R → 0 < θ → θ*(5/8) ≤ ‖p₀‖ →
      0 < σ → σ ≤ tol → |a| ≤ 1 → 0 ≤ h → R*h ≤ θ*(σ*H) →
      (∀ y ∈ closedBall center R,
        ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹ - 1‖ ≤ tol ∧
        (∀ i, (c.metricInCoordinates data y)⁻¹ i i ≤ matrixBound) ∧
        floor ≤ c.profileHeightInChart data scale hs Z f y ∧ Z y ≤ ceiling ∧
        (∀ i j, |K y i j| ≤ h) ∧ |τ*f y| ≤ h ∧
        (∀ k i j, |coordinateChristoffel (c.metricInCoordinates data) y k i j| ≤ h) ∧
        ChartTraceEquation c data scale τ a hs Z f K y ∧
        |f y-(p₀ (y-center)+b₀)| ≤ θ*(R*σ)) →
      ∀ r, 0 < r → r ≤ R → ∃ (p : SpatialPoint →L[ℝ] ℝ) (b : ℝ), θ/2 ≤ ‖p‖ ∧
        ∀ x ∈ closedBall center r, |f x-(p (x-center)+b)| ≤
          θ*(σ*R/ρ^(1+β)*(r/R)^(1+β)) := by
  obtain ⟨ℓ,hℓ,hℓ1,hfloor⟩ := chart_axial_lower_of_floor (M:=M) scale floor ceiling hs
  obtain ⟨e,he,_,_,_,C,hC,hforce⟩ := chart_cordes_bounds_of_floor (M:=M) scale floor ceiling matrixBound hs hM
  obtain ⟨β,hβ,hβ1,ρ,hρ,hρ16,t,ht,decay⟩ := raw_axial_decay_from_one_affine_ball hℓ hℓ1 (mul_nonneg hC hH)
  refine ⟨β,hβ,hβ1,ρ,hρ,hρ16,min e t,lt_min he ht,?_⟩
  intro c data Z f K a τ h U center R θ σ p₀ b₀ hU htarg hOU hZ hf hR hθ hp hσ hσt ha hh hload hchart
  let G := fun y => (c.metricInCoordinates data y)⁻¹
  let χ := axialCoefficient c data scale hs Z f
  let A := fun y => metricAxialPrincipal (G y) (χ y) (gradient f y)
  have hG (i j : SpatialIndex) : ContinuousOn (fun y => G y i j) U := by
    intro y hy
    have hi := (contDiffAt_tensor_inverse (c.metricInCoordinates_contDiffAt data (htarg hy))
      (c.metricInCoordinates_posDef data (htarg hy)).det_pos.ne').continuousAt
    exact (continuousAt_pi.mp (continuousAt_pi.mp hi i) j).continuousWithinAt
  obtain ⟨hχ,hAc⟩ := chart_axial_continuous c data scale hs hU htarg hZ hf
  have hAx (y : SpatialPoint) (hy : y ∈ U) : A y = chartHeightAxial c data scale hs Z f y :=
    (chart_axial_factorization c data scale hs Z f y (htarg hy)).2.2.symm
  apply decay G χ f U center R θ σ p₀ b₀ hU hOU hf hG hχ
    (fun i j => (hAc i j).congr (fun x hx => congrFun (congrFun (hAx x hx) i) j))
    hR hθ hp hσ (hσt.trans (min_le_right _ _))
  · exact fun y hy => (hchart y hy).1.trans (min_le_right _ _)
  · intro y hy
    obtain ⟨_,_,hfl,hce,_,_,_,_,_⟩ := hchart y hy
    exact ⟨hfloor c data Z f y (htarg (hOU hy)) hfl hce,
      (chart_axial_factorization c data scale hs Z f y (htarg (hOU hy))).2.1⟩
  · exact fun y hy => (hchart y hy).2.2.2.2.2.2.2.2
  · intro y hy
    obtain ⟨hg,hd,hfl,hce,hK,hcap,hΓ,heq,_⟩ := hchart y hy
    have hforced := (hforce c data Z f K a τ h y (htarg (hOU hy)) ha hh
      (hg.trans (min_le_left _ _)) hd hfl hce hK hcap hΓ).2.2
    have htrace := chart_principal_eq_ordinary_source c data scale τ a hs Z f K (htarg (hOU hy))
      (hf.contDiffAt (hU.mem_nhds (hOU hy))) heq
    have hsrc : principalValue A f y = ordinarySource c data scale τ a hs Z f K y := by
      simpa only [principalValue,hAx y (hOU hy)] using htrace
    change R*|principalValue A f y| ≤ _
    rw [hsrc]
    calc _ ≤ R*(C*h) := mul_le_mul_of_nonneg_left hforced hR.le
         _ = C*(R*h) := by ring
         _ ≤ C*(θ*(σ*H)) := mul_le_mul_of_nonneg_left hload hC
         _ = _ := by ring

end JSPPenrose.FixedAxisFreezing
