module

public import InteriorEnergy
public import JSPPenrose.MorreyNewtonianPotential
import all ProofAffine.GradientAffine

@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter MeasureTheory Metric Set CompactFlatHessian SmoothCoordinateChart CoupledWarp
open FixedProfileJet ClosedFloorEstimates EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The first equation's Hessian density has a small Newtonian potential in
any chart where the first field has a common affine approximation rate. The
affine comparison itself can vary with the ball. -/
theorem chart_hessian_potential_of_affine_values
    (scale floor ceiling matrixBound α L h : ℝ) (hs : 0 < scale) (hM : 0 ≤ matrixBound)
    (hα : 0 < α) (hα1 : α ≤ 1) (hL : 0 ≤ L) (hh : 0 ≤ h) :
    ∃ distortion > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M) (Z f : SpatialPoint → ℝ)
      (K : TensorField) (a τ : ℝ) (U : Set SpatialPoint) (center : SpatialPoint) (R : ℝ),
      IsOpen U → U ⊆ c.chart.target → closedBall center (2*R) ⊆ U →
      0 < R → R ≤ 1 → |a| ≤ 1 → ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U →
      (∀ y ∈ closedBall center (2*R),
        ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹ - 1‖ ≤ distortion ∧
        (∀ i, (c.metricInCoordinates data y)⁻¹ i i ≤ matrixBound) ∧
        floor ≤ c.profileHeightInChart data scale hs Z f y ∧ Z y ≤ ceiling ∧
        (∀ i j, |K y i j| ≤ h) ∧ |τ * f y| ≤ h ∧
        (∀ k i j, |coordinateChristoffel (c.metricInCoordinates data) y k i j| ≤ h) ∧
        ChartTraceEquation c data scale τ a hs Z f K y) →
      (∀ r, 0 < r → r ≤ R → ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ b : ℝ,
        ∀ y ∈ closedBall center (2*r), |f y-(p y+b)| ≤ L*(2*r)^(1+α)) →
      let μ := volume.withDensity (fun y => ENNReal.ofReal (hessianSquare f y))
      ∀ r, 0 < r → r ≤ R →
        (∫⁻ y in ball center r, ENNReal.ofReal ((dist center y)⁻¹) ∂μ) ≤
          ENNReal.ofReal (C*r^(2*α)) := by
  obtain ⟨δ,hδ,E,hE,henergy⟩ := chart_hessian_morrey_of_affine_values (M:=M)
    scale floor ceiling matrixBound α L h hs hM hα1 hL hh
  have hden : 0 < 1-(1/2:ℝ)^(2*α) := sub_pos.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity))
  refine ⟨δ,hδ,2*E/(1-(1/2:ℝ)^(2*α)),div_nonneg (by positivity) hden.le,?_⟩
  intro c data Z f K a τ U center R hU htarget hOU hR hR1 ha hZ hf hchart hflat μ r hr hrR
  have hm (s : ℝ) (hs0 : 0 < s) (hsR : s ≤ R) :
      μ (closedBall center s) ≤ ENNReal.ofReal (E*s^(1+2*α)) := by
    have hsub : closedBall center (2*s) ⊆ closedBall center (2*R) :=
      closedBall_subset_closedBall (by linarith)
    have hsmall : closedBall center s ⊆ U :=
      (closedBall_subset_closedBall (show s ≤ 2*s by linarith)).trans (hsub.trans hOU)
    obtain ⟨p,b,happrox⟩ := hflat s hs0 hsR
    have he := henergy c data Z f K a τ U center s p b hU htarget (hsub.trans hOU)
      hs0 (hsR.trans hR1) ha hZ hf (by
        intro y hy
        obtain ⟨hg,hdiag,hfl,hceil,hK,hcap,hΓ,ht⟩ := hchart y (hsub hy)
        exact ⟨hg,hdiag,hfl,hceil,hK,hcap,hΓ,ht,happrox y hy⟩)
    have hi := ((GradientAffine.hessianSquare_continuousOn hU hf).mono hsmall).integrableOn_compact
      (μ:=volume) (isCompact_closedBall center s)
    rw [show μ = volume.withDensity (fun y => ENNReal.ofReal (hessianSquare f y)) by rfl,
      withDensity_apply _ isClosed_closedBall.measurableSet, ← ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (hessianSquare_nonnegative f))]
    exact ENNReal.ofReal_le_ofReal he
  have hp := newtonian_potential_le_of_morrey_radius μ center R E (2*α) hR hE (by positivity)
    hm hr hrR
  convert hp using 2
  ring

end JSPPenrose.FixedAxisFreezing

