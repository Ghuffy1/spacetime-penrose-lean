module

public import JSPPenrose.AnalyticPatchCoordinates
public import JSPPenrose.InteriorScalarC0FirstJet
public import JSPPenrose.CorrectedScalarLocalInputs
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
Canonical interior cutoffs provide the normalized scalar's first-jet
bound. Subtracting a fixed smooth lift preserves these bounds with a
constant chosen before the sequence index.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Metric Set
open scoped Topology ContDiff Manifold

theorem exists_fixed_scalar_firstJet_bound
    (region : Set SpatialPoint) (hcompact : IsCompact region)
    (hconvex : Convex ℝ region) (hunique : UniqueDiffOn ℝ region)
    (function : SpatialPoint → ℝ) (hsmooth : ContDiffOn ℝ 2 function region) :
    ∃ bound ≥ (0 : ℝ),
      (∀ point ∈ region, ‖scalarFirstJetWithin region function point‖ ≤ bound) ∧
      ∀ first ∈ region, ∀ last ∈ region,
        dist (fderivWithin ℝ function region first) (fderivWithin ℝ function region last) ≤
          bound * dist first last ^ (1 / 2 : ℝ) := by
  let derivative := fderivWithin ℝ function region
  have hderivative : ContDiffOn ℝ 1 derivative region :=
    hsmooth.fderivWithin hunique (by norm_num)
  obtain ⟨jetBound, hjetBound⟩ := hcompact.exists_bound_of_continuousOn
    (scalarFirstJetWithin_continuousOn (hsmooth.of_le (by norm_num)) hunique)
  obtain ⟨secondBound, hsecondBound⟩ := hcompact.exists_bound_of_continuousOn
    (hderivative.continuousOn_fderivWithin hunique le_rfl)
  let positiveSecond := max 0 secondBound
  let diameterRoot := (Metric.diam region) ^ (1 / 2 : ℝ)
  let bound := max 0 jetBound + positiveSecond * diameterRoot
  have hpositiveSecond : 0 ≤ positiveSecond := le_max_left _ _
  have hdiameterRoot : 0 ≤ diameterRoot := Real.rpow_nonneg Metric.diam_nonneg _
  have hbound : 0 ≤ bound := add_nonneg (le_max_left _ _) (mul_nonneg hpositiveSecond hdiameterRoot)
  have hlinearHolder (first : SpatialPoint) (hfirst : first ∈ region)
      (last : SpatialPoint) (hlast : last ∈ region) :
      dist first last ≤ diameterRoot * dist first last ^ (1 / 2 : ℝ) := by
    have hdist := Metric.dist_le_diam_of_mem hcompact.isBounded hfirst hlast
    have hroot := Real.rpow_le_rpow dist_nonneg hdist (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hfactor : dist first last ^ (1 / 2 : ℝ) * dist first last ^ (1 / 2 : ℝ) =
        dist first last := by
      rw [← Real.rpow_add' dist_nonneg (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≠ 0)]
      norm_num
    calc
      dist first last = dist first last ^ (1 / 2 : ℝ) * dist first last ^ (1 / 2 : ℝ) := hfactor.symm
      _ ≤ diameterRoot * dist first last ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg dist_nonneg _)
  refine ⟨bound, hbound, ?_, ?_⟩
  · intro point hpoint
    exact (hjetBound point hpoint).trans (by
      dsimp only [bound]
      exact (le_max_right _ _).trans (le_add_of_nonneg_right (mul_nonneg hpositiveSecond hdiameterRoot)))
  · intro first hfirst last hlast
    have hderivativeLipschitz : dist (derivative first) (derivative last) ≤
        positiveSecond * dist first last := by
      simpa only [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderivWithin_le
        hderivative.differentiableOn_one
        (fun point hpoint => (hsecondBound point hpoint).trans (le_max_right _ _))
        hconvex hlast hfirst
    calc
      _ ≤ positiveSecond * dist first last := hderivativeLipschitz
      _ ≤ positiveSecond * (diameterRoot * dist first last ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hlinearHolder first hfirst last hlast) hpositiveSecond
      _ ≤ bound * dist first last ^ (1 / 2 : ℝ) := by
        dsimp only [bound]
        have hrootNonnegative : 0 ≤ dist first last ^ (1 / 2 : ℝ) :=
          Real.rpow_nonneg dist_nonneg _
        nlinarith [mul_nonneg (le_max_left 0 jetBound) hrootNonnegative]

theorem firstJet_estimates_sub_const_mul
    (region : Set SpatialPoint) (hunique : UniqueDiffOn ℝ region)
    (function lift : SpatialPoint → ℝ) (hfunction : ContDiffOn ℝ 1 function region)
    (hlift : ContDiffOn ℝ 1 lift region) (scale bound liftBound : ℝ)
    (hscale : |scale| ≤ 1)
    (hjet : ∀ point ∈ region, ‖scalarFirstJetWithin region function point‖ ≤ bound)
    (hliftJet : ∀ point ∈ region, ‖scalarFirstJetWithin region lift point‖ ≤ liftBound)
    (hholder : ∀ first ∈ region, ∀ last ∈ region,
      dist (fderivWithin ℝ function region first) (fderivWithin ℝ function region last) ≤
        bound * dist first last ^ (1 / 2 : ℝ))
    (hliftHolder : ∀ first ∈ region, ∀ last ∈ region,
      dist (fderivWithin ℝ lift region first) (fderivWithin ℝ lift region last) ≤
        liftBound * dist first last ^ (1 / 2 : ℝ)) :
    ContDiffOn ℝ 1 (fun point => function point - scale * lift point) region ∧
      (∀ point ∈ region,
        ‖scalarFirstJetWithin region (fun other => function other - scale * lift other) point‖ ≤
          bound + liftBound) ∧
      ∀ first ∈ region, ∀ last ∈ region,
        dist (fderivWithin ℝ (fun point => function point - scale * lift point) region first)
          (fderivWithin ℝ (fun point => function point - scale * lift point) region last) ≤
          (bound + liftBound) * dist first last ^ (1 / 2 : ℝ) := by
  have hsmooth : ContDiffOn ℝ 1 (fun point => function point - scale * lift point) region :=
    hfunction.sub (contDiffOn_const.mul hlift)
  have hderivative (point : SpatialPoint) (hpoint : point ∈ region) :
      fderivWithin ℝ (fun other => function other - scale * lift other) region point =
        fderivWithin ℝ function region point - scale • fderivWithin ℝ lift region point := by
    rw [fderivWithin_fun_sub (hunique point hpoint) (hfunction.differentiableOn_one point hpoint)
      ((hlift.differentiableOn_one point hpoint).const_mul scale),
      fderivWithin_const_mul (hunique point hpoint) (hlift.differentiableOn_one point hpoint)]
  refine ⟨hsmooth, ?_, ?_⟩
  · intro point hpoint
    have hjetIdentity :
        scalarFirstJetWithin region (fun other => function other - scale * lift other) point =
          scalarFirstJetWithin region function point - scale • scalarFirstJetWithin region lift point := by
      apply Prod.ext
      · rfl
      · exact hderivative point hpoint
    rw [hjetIdentity]
    calc
      _ ≤ ‖scalarFirstJetWithin region function point‖ +
          ‖scale • scalarFirstJetWithin region lift point‖ := norm_sub_le _ _
      _ = ‖scalarFirstJetWithin region function point‖ +
          |scale| * ‖scalarFirstJetWithin region lift point‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ bound + 1 * liftBound :=
        add_le_add (hjet point hpoint) (mul_le_mul hscale (hliftJet point hpoint) (norm_nonneg _) zero_le_one)
      _ = bound + liftBound := by rw [one_mul]
  · intro first hfirst last hlast
    rw [hderivative first hfirst, hderivative last hlast]
    have hsplit :
        (fderivWithin ℝ function region first - scale • fderivWithin ℝ lift region first) -
          (fderivWithin ℝ function region last - scale • fderivWithin ℝ lift region last) =
        (fderivWithin ℝ function region first - fderivWithin ℝ function region last) -
          scale • (fderivWithin ℝ lift region first - fderivWithin ℝ lift region last) := by
      rw [smul_sub]
      abel
    rw [dist_eq_norm, hsplit]
    calc
      _ ≤ ‖fderivWithin ℝ function region first - fderivWithin ℝ function region last‖ +
          ‖scale • (fderivWithin ℝ lift region first - fderivWithin ℝ lift region last)‖ := norm_sub_le _ _
      _ = dist (fderivWithin ℝ function region first) (fderivWithin ℝ function region last) +
          |scale| * dist (fderivWithin ℝ lift region first) (fderivWithin ℝ lift region last) := by
        rw [norm_smul, Real.norm_eq_abs, ← dist_eq_norm, ← dist_eq_norm]
      _ ≤ bound * dist first last ^ (1 / 2 : ℝ) +
          1 * (liftBound * dist first last ^ (1 / 2 : ℝ)) :=
        add_le_add (hholder first hfirst last hlast)
          (mul_le_mul hscale (hliftHolder first hfirst last hlast) dist_nonneg zero_le_one)
      _ = (bound + liftBound) * dist first last ^ (1 / 2 : ℝ) := by ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace InteriorScalarPatch

def cutoff (patch : InteriorScalarPatch M) : ContDiffBump patch.base where
  rIn := 5 * patch.radius
  rOut := 6 * patch.radius
  rIn_pos := by nlinarith [patch.radius_pos]
  rIn_lt_rOut := by nlinarith [patch.radius_pos]

def cutoffImage (patch : InteriorScalarPatch M) : Set M :=
  patch.coordinates.parametrization '' tsupport patch.cutoff

theorem cutoffSupport_subset_target (patch : InteriorScalarPatch M) :
    tsupport patch.cutoff ⊆ (interiorSmoothCoordinateChart patch.center).chart.target := by
  intro point hpoint
  rw [patch.cutoff.tsupport_eq] at hpoint
  apply patch.closedBall_subset_target
  exact closedBall_subset_closedBall (show 6 * patch.radius ≤ patch.outerRadius from by
    dsimp only [radius]
    nlinarith [patch.outerRadius_pos]) hpoint

theorem cutoffImage_isCompact (patch : InteriorScalarPatch M) : IsCompact patch.cutoffImage :=
  patch.cutoff.hasCompactSupport.image_of_continuousOn
    (((interiorSmoothCoordinateChart patch.center).inverse_smooth.mono
      patch.cutoffSupport_subset_target).continuousOn)

theorem cutoffImage_subset_interior (patch : InteriorScalarPatch M) :
    patch.cutoffImage ⊆ (𝓡∂ 3).interior M := by
  rintro _ ⟨point, hpoint, rfl⟩
  apply interiorEuclideanChart_source_subset_interior patch.center
  exact (interiorSmoothCoordinateChart patch.center).chart.map_target (patch.cutoffSupport_subset_target hpoint)

theorem target_subset_cutoffSupport (patch : InteriorScalarPatch M) :
    patch.coordinates.target ⊆ tsupport patch.cutoff := by
  intro point hpoint
  rw [patch.cutoff.tsupport_eq]
  exact closedBall_subset_closedBall (show patch.radius ≤ 6 * patch.radius from by
    nlinarith [patch.radius_pos]) hpoint

theorem target_uniqueDiffOn (patch : InteriorScalarPatch M) :
    UniqueDiffOn ℝ patch.coordinates.target := by
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  exact ⟨patch.base, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ patch.radius_pos)⟩

theorem exists_uniform_firstJet_of_normalized_equation
    (patch : InteriorScalarPatch M) (data : SmoothInitialData M)
    (drift regularizer forcing : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hregularizerNonzero : ∀ point, regularizer point ≠ 0) :
    ∃ constant ≥ (0 : ℝ), ∀ (function : M → ℝ) (scale bound : ℝ),
      0 ≤ bound → |scale| ≤ 1 → scale ≠ 0 →
      (∀ point ∈ patch.cutoffImage, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) →
      (∀ point ∈ patch.cutoffImage,
        -data.laplacian function point = data.regularizedLaplacianSource function drift
          (fun other => scale * regularizer other) (fun other => scale * forcing other) point) →
      (∀ point ∈ patch.cutoffImage, |function point| ≤ bound) →
      (∀ point ∈ patch.coordinates.target,
        ‖scalarFirstJetWithin patch.coordinates.target (function ∘ patch.coordinates.parametrization) point‖ ≤
          constant * (1 + bound)) ∧
      ∀ first ∈ patch.coordinates.target, ∀ last ∈ patch.coordinates.target,
        dist (fderivWithin ℝ (function ∘ patch.coordinates.parametrization) patch.coordinates.target first)
          (fderivWithin ℝ (function ∘ patch.coordinates.parametrization) patch.coordinates.target last) ≤
            constant * (1 + bound) * dist first last ^ (1 / 2 : ℝ) := by
  have h2 : patch.radius < 2 * patch.radius := by nlinarith [patch.radius_pos]
  have h3 : 2 * patch.radius < 3 * patch.radius := by nlinarith [patch.radius_pos]
  have h4 : 3 * patch.radius < 4 * patch.radius := by nlinarith [patch.radius_pos]
  have h5 : 4 * patch.radius < 5 * patch.radius := by nlinarith [patch.radius_pos]
  have hnonempty : (tsupport patch.cutoff).Nonempty := by
    rw [patch.cutoff.tsupport_eq]
    exact ⟨patch.base, mem_closedBall_self patch.cutoff.rOut_pos.le⟩
  obtain ⟨constant, hconstant, hestimate⟩ :=
    (interiorSmoothCoordinateChart patch.center).exists_uniform_normalized_interior_scalar_firstJet
      data drift regularizer forcing hdrift hregularizer hforcing hregularizerNonzero
      patch.cutoff patch.cutoff.contDiff patch.cutoff.hasCompactSupport hnonempty
      patch.cutoffSupport_subset_target patch.base patch.radius_pos h2 h3 h4 h5
      (fun _ hpoint => patch.cutoff.one_of_mem_closedBall hpoint)
  refine ⟨constant, hconstant, ?_⟩
  intro function scale bound hbound hscale hscaleNonzero hfunction hequation hvalue
  exact hestimate function scale bound hbound hscale hscaleNonzero
    (fun point hpoint => hfunction _ ⟨point, hpoint, rfl⟩)
    (fun point hpoint => hequation _ ⟨point, hpoint, rfl⟩)
    (fun point hpoint => hvalue _ ⟨point, hpoint, rfl⟩)

theorem exists_eventual_corrected_firstJet
    (patch : InteriorScalarPatch M) (data : SmoothInitialData M)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerNonzero : ∀ point, regularizer point ≠ 0)
    (raw corrected : ℕ → M → ℝ) (scale : ℕ → ℝ) (bound : ℝ) (hbound : 0 ≤ bound)
    (hscale : ∀ᶠ index in atTop, |scale index| ≤ 1 ∧ scale index ≠ 0)
    (hraw : ∀ᶠ index in atTop, ∀ point ∈ patch.cutoffImage,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (raw index) point)
    (hvalue : ∀ᶠ index in atTop, ∀ point ∈ patch.cutoffImage, |raw index point| ≤ bound)
    (hcorrected : ∀ᶠ index in atTop, ∀ point ∈ patch.cutoffImage,
      corrected index =ᶠ[𝓝 point] fun other => raw index other - scale index * lift other)
    (hequation : ∀ᶠ index in atTop, ∀ point ∈ patch.cutoffImage,
      -data.laplacian (raw index) point = data.regularizedLaplacianSource (raw index) drift
        (fun other => scale index * regularizer other) (fun other => scale index * forcing other) point) :
    ∃ patchBound ≥ (0 : ℝ), ∀ᶠ index in atTop,
      ContDiffOn ℝ 1 (corrected index ∘ patch.coordinates.parametrization) patch.coordinates.target ∧
      (∀ point ∈ patch.coordinates.target,
        ‖scalarFirstJetWithin patch.coordinates.target
          (corrected index ∘ patch.coordinates.parametrization) point‖ ≤ patchBound) ∧
      ∀ first ∈ patch.coordinates.target, ∀ last ∈ patch.coordinates.target,
        dist (fderivWithin ℝ (corrected index ∘ patch.coordinates.parametrization) patch.coordinates.target first)
          (fderivWithin ℝ (corrected index ∘ patch.coordinates.parametrization) patch.coordinates.target last) ≤
            patchBound * dist first last ^ (1 / 2 : ℝ) := by
  have hliftCoordinate : ContDiffOn ℝ 2 (lift ∘ patch.coordinates.parametrization) patch.coordinates.target :=
    patch.coordinates.scalar_contDiffOn (by norm_num : (2 : ℕ∞ω) ≤ ∞) lift
      (fun point _ => (hlift.contMDiffAt (x := patch.coordinates.parametrization point)).of_le (by norm_num))
  obtain ⟨liftBound, hliftBound, hliftJet, hliftHolder⟩ := exists_fixed_scalar_firstJet_bound
    patch.coordinates.target (isCompact_closedBall _ _) (convex_closedBall _ _)
    patch.target_uniqueDiffOn (lift ∘ patch.coordinates.parametrization) hliftCoordinate
  obtain ⟨constant, hconstant, hestimate⟩ := patch.exists_uniform_firstJet_of_normalized_equation
    data drift regularizer forcing hdrift hregularizer hforcing hregularizerNonzero
  refine ⟨constant * (1 + bound) + liftBound, by positivity, ?_⟩
  filter_upwards [hscale, hraw, hvalue, hcorrected, hequation]
    with index hscaleIndex hrawIndex hvalueIndex hcorrectedIndex hequationIndex
  obtain ⟨hjet, hholder⟩ := hestimate (raw index) (scale index) bound hbound
    hscaleIndex.1 hscaleIndex.2 hrawIndex hequationIndex hvalueIndex
  have hrawCoordinate : ContDiffOn ℝ 1 (raw index ∘ patch.coordinates.parametrization) patch.coordinates.target :=
    patch.coordinates.scalar_contDiffOn (by norm_num : (1 : ℕ∞ω) ≤ ∞) (raw index)
      (fun point hpoint => (hrawIndex _ ⟨point, patch.target_subset_cutoffSupport hpoint, rfl⟩).of_le
        (by norm_num))
  have hequal : EqOn (corrected index ∘ patch.coordinates.parametrization)
      (fun point => (raw index ∘ patch.coordinates.parametrization) point -
        scale index * (lift ∘ patch.coordinates.parametrization) point) patch.coordinates.target := by
    intro point hpoint
    exact (hcorrectedIndex _ ⟨point, patch.target_subset_cutoffSupport hpoint, rfl⟩).eq_of_nhds
  obtain ⟨hsmooth, hboundJet, hboundHolder⟩ := firstJet_estimates_sub_const_mul
    patch.coordinates.target patch.target_uniqueDiffOn (raw index ∘ patch.coordinates.parametrization)
    (lift ∘ patch.coordinates.parametrization) hrawCoordinate (hliftCoordinate.of_le (by norm_num))
    (scale index) (constant * (1 + bound)) liftBound hscaleIndex.1
    hjet hliftJet hholder hliftHolder
  have hderivative (point : SpatialPoint) (hpoint : point ∈ patch.coordinates.target) :
      fderivWithin ℝ (corrected index ∘ patch.coordinates.parametrization) patch.coordinates.target point =
        fderivWithin ℝ (fun other => (raw index ∘ patch.coordinates.parametrization) other -
          scale index * (lift ∘ patch.coordinates.parametrization) other) patch.coordinates.target point :=
    fderivWithin_congr' hequal hpoint
  refine ⟨hsmooth.congr hequal, ?_, ?_⟩
  · intro point hpoint
    have hjetEqual : scalarFirstJetWithin patch.coordinates.target
        (corrected index ∘ patch.coordinates.parametrization) point =
      scalarFirstJetWithin patch.coordinates.target
        (fun other => (raw index ∘ patch.coordinates.parametrization) other -
          scale index * (lift ∘ patch.coordinates.parametrization) other) point := by
      exact Prod.ext (hequal hpoint) (hderivative point hpoint)
    rw [hjetEqual]
    exact hboundJet point hpoint
  · intro first hfirst last hlast
    rw [hderivative first hfirst, hderivative last hlast]
    exact hboundHolder first hfirst last hlast

end InteriorScalarPatch

end

end JSPPenrose
