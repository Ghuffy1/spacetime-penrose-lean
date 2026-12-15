module
public import ScaledChartForcing
import all ProfileEstimates.UniformProfileRegularity

@[expose] public section
noncomputable section
namespace JSPPenrose.FixedProfileJet
open MeasureTheory Metric Set Manifold SmoothCoordinateChart GradientPhase
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

/-- With height and background bounds fixed, the physical trace controls the drift
linearly and the weighted intrinsic Hessian error quadratically in the forcing scale.
The constants precede both the scale `h` and the solutions. -/
theorem physical_bochner_and_drift (scale floor ceiling M₀ V : ℝ)
    (hs : 0 < scale) (hM : 0 ≤ M₀) (hV : 0 ≤ V) :
    ∃ κ > (0:ℝ), ∃ N ≥ (0:ℝ), ∃ L ≥ (0:ℝ), ∀ h > (0:ℝ),
      ∀ (D : Set M) (data : SmoothInitialData M) (F Z : M → ℝ) (a τ : ℝ),
      |a| ≤ 1 → SolvesFirstTrace D data F Z a scale τ hs →
      ∀ (c : SmoothCoordinateChart M) (y : SpatialPoint), y ∈ c.chart.target →
      c.chart.symm y ∈ interior D ∩ (𝓡∂ 3).interior M →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (c.chart.symm y) →
      let g := c.metricInCoordinates data
      let f := F ∘ c.chart.symm
      let z := Z ∘ c.chart.symm
      let K := c.tensorInCoordinates data
      (∀ i, (g y)⁻¹ i i ≤ M₀) → (∀ i j, |K y i j| ≤ h) →
      (∀ i j, |coordinateRicci g y i j| ≤ h^2) →
      floor ≤ c.profileHeightInChart data scale hs z f y → z y ≤ ceiling →
      |τ*f y| ≤ h → c.volumeDensity data y ≤ V →
      κ * (c.volumeDensity data y * data.intrinsicTensorNormSq (data.hessianTensor F) (c.chart.symm y)) - N*h^2
        ≤ c.bochnerDivergenceDensity data f y ∧
      ‖chartDeficitDrift c data scale τ a hs f z K y‖ ≤ L*h := by
  obtain ⟨κ,hκ,N,hN,boch⟩ := scaled_chart_bochner_lower (M := M) scale floor ceiling M₀ hs hM
  obtain ⟨L,hL,drift⟩ := scaled_chart_drift (M := M) scale floor ceiling M₀ V hs hM hV
  refine ⟨κ,hκ,V*N,mul_nonneg hV hN,L,hL,?_⟩
  intro h hh D data F Z a τ ha hfirst c y hy hreg hF g f z K hg hK hRic hf hz hcap hρ
  refine ⟨?_,drift h hh c data f z K a τ y hy ha hg hK hf hz hcap hρ⟩
  have hb := boch h hh D data F Z a τ ha hfirst c y hy hreg hg hK hRic hf hz hcap
  have hH : coordinateHessian g f y = jetHessian g y (fderiv ℝ f y) (fderiv ℝ (fderiv ℝ f) y) := by
    funext i j
    unfold coordinateHessian jetHessian
    rw [Elliptic.secondPartial_eq_fderiv_fderiv (hfirst c y hy hreg).1 i j]
    rfl
  have hnorm := c.hessian_normSquare_eq_coordinate data F hy hF
  change data.intrinsicTensorNormSq (data.hessianTensor F) _ =
    tensorNormSq (g y)⁻¹ (coordinateHessian g f y) at hnorm
  rw [hH] at hnorm
  change c.volumeDensity data y * (κ * _ - N*h^2) ≤ _ at hb
  rw [← hnorm] at hb
  have herr := mul_le_mul_of_nonneg_right hρ (mul_nonneg hN (sq_nonneg h))
  nlinarith only [hb,herr]

end JSPPenrose.FixedProfileJet
