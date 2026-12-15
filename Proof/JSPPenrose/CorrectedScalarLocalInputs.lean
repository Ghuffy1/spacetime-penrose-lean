module

public import JSPPenrose.HalfSpaceC1WeakLimit

/-!
Local inputs for a normalized scalar after subtraction of the fixed
Neumann lift. Compact raw C0 bounds give compact corrected C0 bounds.
The equation and boundary derivative are transferred by local germs.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_uniform_corrected_bound_on_compact
    (compact : Set M) (hcompact : IsCompact compact) (lift : M → ℝ)
    (hlift : ContinuousOn lift compact) (bound : ℝ) (hbound : 0 ≤ bound) :
    ∃ correctedBound ≥ (0 : ℝ), ∀ (raw : M → ℝ) (scale : ℝ),
      |scale| ≤ 1 → (∀ point ∈ compact, |raw point| ≤ bound) →
      ∀ point ∈ compact, |raw point - scale * lift point| ≤ correctedBound := by
  obtain ⟨liftBound, hliftBound⟩ := hcompact.exists_bound_of_continuousOn hlift
  let correctedBound := bound + max 0 liftBound
  refine ⟨correctedBound, by dsimp only [correctedBound]; positivity, ?_⟩
  intro raw scale hscale hraw point hpoint
  have hliftValue : |lift point| ≤ max 0 liftBound := by
    have hnorm : |lift point| ≤ liftBound := by
      simpa only [Real.norm_eq_abs] using hliftBound point hpoint
    exact hnorm.trans (le_max_right _ _)
  calc
    |raw point - scale * lift point| ≤ |raw point| + |scale * lift point| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (raw point) (-(scale * lift point))
    _ = |raw point| + |scale| * |lift point| := by rw [abs_mul]
    _ ≤ bound + 1 * max 0 liftBound :=
      add_le_add (hraw point hpoint) (mul_le_mul hscale hliftValue (abs_nonneg _) zero_le_one)
    _ = correctedBound := by simp only [one_mul, correctedBound]

theorem exists_eventual_corrected_bound_on_compact
    (compact : Set M) (hcompact : IsCompact compact) (lift : M → ℝ)
    (hlift : ContinuousOn lift compact) (raw corrected : ℕ → M → ℝ)
    (scales : ℕ → ℝ) (bound : ℝ) (hbound : 0 ≤ bound)
    (hscale : ∀ᶠ index in atTop, |scales index| ≤ 1)
    (hraw : ∀ᶠ index in atTop, ∀ point ∈ compact, |raw index point| ≤ bound)
    (hcorrected : ∀ᶠ index in atTop, EqOn (corrected index)
      (fun point => raw index point - scales index * lift point) compact) :
    ∃ correctedBound ≥ (0 : ℝ), ∀ᶠ index in atTop,
      ∀ point ∈ compact, |corrected index point| ≤ correctedBound := by
  obtain ⟨correctedBound, hnonnegative, hestimate⟩ :=
    exists_uniform_corrected_bound_on_compact compact hcompact lift hlift bound hbound
  refine ⟨correctedBound, hnonnegative, ?_⟩
  filter_upwards [hscale, hraw, hcorrected] with index hscaleIndex hrawIndex hcorrectedIndex
  intro point hpoint
  rw [hcorrectedIndex hpoint]
  exact hestimate (raw index) (scales index) hscaleIndex hrawIndex point hpoint

theorem corrected_contMDiffAt_of_germ
    {raw corrected lift : M → ℝ} {point : M} (scale : ℝ)
    (hraw : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 raw point)
    (hlift : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 lift point)
    (hcorrected : corrected =ᶠ[𝓝 point] fun other => raw other - scale * lift other) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 corrected point := by
  have hscaled : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (fun other => scale * lift other) point :=
    contMDiffAt_const.mul hlift
  exact (hraw.sub hscaled).congr_of_eventuallyEq hcorrected

namespace BoundaryPoint

theorem corrected_regularized_equation_at_of_germ
    (data : SmoothInitialData M) (raw corrected lift drift regularizer forcing : M → ℝ)
    (scale : ℝ) (point : M)
    (hraw : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 raw point)
    (hlift : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 lift point)
    (hcorrected : corrected =ᶠ[𝓝 point] fun other => raw other - scale * lift other)
    (hequation : -data.laplacian raw point =
      data.regularizedLaplacianSource raw drift
        (fun other => scale * regularizer other) (fun other => scale * forcing other) point) :
    -data.laplacian corrected point =
      data.regularizedLaplacianSource (fun other => corrected other + scale * lift other) drift
        (fun other => scale * regularizer other) (fun other => scale * forcing other) point +
          scale * data.laplacian lift point := by
  have hcorrectedSmooth : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2
      (fun other => raw other - scale * lift other) point :=
    hraw.sub (show ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (fun other => scale * lift other) point from
      contMDiffAt_const.mul hlift)
  have hequation' := corrected_regularized_equation_at data raw lift drift regularizer forcing
    scale point hraw hlift hequation
  have hshifted : (fun other => corrected other + scale * lift other)
      =ᶠ[𝓝 point] (fun other => (raw other - scale * lift other) + scale * lift other) := by
    filter_upwards [hcorrected] with other hother
    rw [hother]
  rw [data.laplacian_eq_of_eventuallyEq hcorrected hcorrectedSmooth]
  have hsource : data.regularizedLaplacianSource
      (fun other => corrected other + scale * lift other) drift
      (fun other => scale * regularizer other) (fun other => scale * forcing other) point =
        data.regularizedLaplacianSource
          (fun other => (raw other - scale * lift other) + scale * lift other) drift
          (fun other => scale * regularizer other) (fun other => scale * forcing other) point := by
    simp only [SmoothInitialData.regularizedLaplacianSource,
      data.regularizedGradientNorm_eq_of_eventuallyEq (fun other => scale * regularizer other) hshifted]
  rw [hsource]
  exact hequation'

theorem corrected_neumann_at_of_germ
    (data : SmoothInitialData M) (raw corrected lift : M → ℝ)
    (scale : ℝ) (point : BoundaryPoint M)
    (hraw : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) raw point.val)
    (hlift : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) lift point.val)
    (hcorrected : corrected =ᶠ[𝓝 point.val] fun other => raw other - scale * lift other)
    (hrawNeumann : mvfderiv (I := 𝓡∂ 3) raw point.val (data.boundaryUnitNormal.value point) = -scale)
    (hliftNeumann : mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1) :
    mvfderiv (I := 𝓡∂ 3) corrected point.val (data.boundaryUnitNormal.value point) = 0 := by
  rw [mvfderiv_eq_of_eventuallyEq hcorrected]
  exact corrected_neumann_at data raw lift scale point hraw hlift hrawNeumann hliftNeumann

end BoundaryPoint

end

end JSPPenrose
