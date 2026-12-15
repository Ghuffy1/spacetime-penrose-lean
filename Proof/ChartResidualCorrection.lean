module

public import LocalResidualCorrection
public import JSPPenrose.LocalUniformResidualFromValues
import all Freezing.FromValues
import all Freezing.Axis
import all ProofAffine.GradientAffine

@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FixedAxisFreezing
open Filter MeasureTheory Metric Set NormedSpace CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity SmoothCoordinateChart CoupledWarp ScreenedLaplacian
open scoped Topology ContDiff ENNReal RealInnerProductSpace Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Given a required sup tolerance, produce value/metric tolerances that suffice
for the whole-space screened correction of the actual frozen chart residual. -/
theorem local_chart_small_continuous_correction (center : SpatialPoint) {r R ℓ S : ℝ}
    (hr : 0 ≤ r) (hrR : r<R) (hℓ : 0<ℓ) (hℓ₁ : ℓ≤1) (hS : 0≤S) {ε : ℝ} (hε : 0<ε) :
    ∃ tolerance > (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (scale τ a : ℝ) (hs : 0<scale) (Z f : SpatialPoint → ℝ) (K : TensorField)
      (U : Set SpatialPoint) (p : SpatialPoint →L[ℝ] ℝ) (b σ e : ℝ),
      IsOpen U → U ⊆ c.chart.target → closedBall center R ⊆ U →
      ContDiffOn ℝ 1 Z U → ContDiffOn ℝ 2 f U → 1/2 ≤ ‖p‖ → 0<σ → 0≤e → e≤ℓ/54 → e≤tolerance → σ≤tolerance →
      let O := closedBall center R
      let I := closedBall center r
      let χ := axialCoefficient c data scale hs Z f
      let w := normalizedAffineError f p b σ
      let v := (InnerProductSpace.toDual ℝ SpatialPoint).symm p
      let B := fun y => axialPrincipalMatrix (χ y) (normalize v)
      let s := fun y => σ⁻¹*ordinarySource c data scale τ a hs Z f K y
      let res := fun y => principalValue B w y-s y
      (∀ y ∈ O, ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖ ≤ e) →
      (∀ y ∈ O, ℓ ≤ χ y) → (∀ y ∈ O, |f y-(p y+b)| ≤ σ) →
      (∀ y ∈ O, |s y| ≤ S) →
      (∀ y ∈ O, FixedProfileJet.ChartTraceEquation c data scale τ a hs Z f K y) →
      LocalResidualCorrection I (normalize v) χ res ε := by
  obtain ⟨ξ,hξ,hsmall⟩ := small_squared_residual_correction hℓ hℓ₁ hε
  obtain ⟨tol,htol,hfreeze⟩ := local_chart_uniform_squared_residual_from_values (M:=M)
    center hr hrR hℓ hℓ₁ hS hξ
  refine ⟨tol,htol,?_⟩
  intro c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp hσ he heℓ heTol hσTol
    O I χ w v B s res hmetric hlow hflat hsBd htrace
  obtain ⟨hmem,hn⟩ := hfreeze c data scale τ a hs Z f K U p b σ e ho hu hOU hZ hf hp hσ he heℓ heTol hσTol
    hmetric hlow hflat hsBd htrace
  have hIO : I ⊆ O := closedBall_subset_closedBall hrR.le
  have hIU := hIO.trans hOU
  have hnorm : ‖v‖ = ‖p‖ := (InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map p
  have hne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; linarith only [hp])
  have hχc := (chart_axial_continuous c data scale hs ho hu hZ hf).1
  apply hsmall I isClosed_closedBall.measurableSet (normalize v) (norm_normalize hne) χ res
    ((hχc.mono hIU).aestronglyMeasurable isClosed_closedBall.measurableSet) _ hmem hn
  intro y hy
  exact ⟨hlow y (hIO hy), (chart_axial_factorization c data scale hs Z f y (hu (hIU hy))).2.1⟩

end JSPPenrose.FixedAxisFreezing

#print axioms JSPPenrose.FixedAxisFreezing.local_chart_small_continuous_correction

