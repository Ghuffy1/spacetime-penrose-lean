module

public import JSPPenrose.InteriorPatchFirstJet
public import JSPPenrose.BoundaryPatchFirstJet

/-!
Uniform local C0 control and the actual normalized equation give the
eventual first-jet estimates on a countable compact coordinate cover.
The hypotheses are simultaneous on each fixed compact set, as supplied
by the radial exhaustion. The scalar derivatives are estimated here.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Metric Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace BoundaryScalarPatch

theorem parametrization_isInterior_of_positive {data : SmoothInitialData M}
    (patch : BoundaryScalarPatch data) {point : SpatialPoint}
    (hpoint : point ∈ tsupport patch.cutoff) (hpositive : 0 < point 0) :
    (𝓡∂ 3).IsInteriorPoint (patch.coordinates.parametrization point) := by
  have hrange : point ∈ range (𝓡∂ 3) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hpositive.le
  have hsource := patch.cutoffRegion_subset_source ⟨hpoint, hrange⟩
  have htarget := patch.maps_halfSpace ⟨hsource, hrange⟩
  have hpositiveChange : 0 < patch.change point 0 := by
    rw [patch.change_normal]
    exact hpositive
  have hmodelInterior : patch.change point ∈ interior (range (𝓡∂ 3)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hpositiveChange
  have hchartInterior := (extChartAt_target_eventuallyEqSet_of_mem htarget).symm.mem_interior hmodelInterior
  have hmanifoldSource : (extChartAt (𝓡∂ 3) patch.center.val).symm (patch.change point) ∈
      (chartAt (EuclideanHalfSpace 3) patch.center.val).source := by
    simpa only [extChartAt_source] using
      (extChartAt (𝓡∂ 3) patch.center.val).map_target htarget
  have hinterior : (𝓡∂ 3).IsInteriorPoint
      ((extChartAt (𝓡∂ 3) patch.center.val).symm (patch.change point)) := by
    apply ((𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (EuclideanHalfSpace 3) patch.center.val) hmanifoldSource).mpr
    change extChartAt (𝓡∂ 3) patch.center.val
      ((extChartAt (𝓡∂ 3) patch.center.val).symm (patch.change point)) ∈
        interior (extChartAt (𝓡∂ 3) patch.center.val).target
    rwa [(extChartAt (𝓡∂ 3) patch.center.val).right_inv htarget]
  have hformula : (patch.change : SpatialPoint → SpatialPoint) =
      BoundaryShear.shearMap 0 patch.coefficient := patch.formula
  simpa only [coordinates, BoundaryPoint.shearParametrization, Function.comp_def,
    hformula] using hinterior

end BoundaryScalarPatch

namespace ScalarAnalyticPatchLabel

def cutoffImage {data : SmoothInitialData M} (patch : ScalarAnalyticPatchLabel data) : Set M :=
  Sum.elim InteriorScalarPatch.cutoffImage BoundaryScalarPatch.cutoffImage patch

theorem cutoffImage_isCompact {data : SmoothInitialData M} (patch : ScalarAnalyticPatchLabel data) :
    IsCompact patch.cutoffImage := by
  rcases patch with interiorPatch | boundaryPatch
  · exact interiorPatch.cutoffImage_isCompact
  · exact boundaryPatch.cutoffImage_isCompact

theorem exists_eventual_corrected_firstJet
    (data : SmoothInitialData M) (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerNonzero : ∀ point, regularizer point ≠ 0)
    (raw corrected : ℕ → M → ℝ) (scale : ℕ → ℝ)
    (hscale : ∀ᶠ index in atTop, |scale index| ≤ 1 ∧ scale index ≠ 0)
    (hraw : ∀ compact : Set M, IsCompact compact →
      ∀ᶠ index in atTop, ∀ point ∈ compact, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (raw index) point)
    (hvalue : ∀ compact : Set M, IsCompact compact → ∃ bound ≥ (0 : ℝ),
      ∀ᶠ index in atTop, ∀ point ∈ compact, |raw index point| ≤ bound)
    (hcorrected : ∀ compact : Set M, IsCompact compact →
      ∀ᶠ index in atTop, ∀ point ∈ compact,
        corrected index =ᶠ[𝓝 point] fun other => raw index other - scale index * lift other)
    (hequation : ∀ compact : Set M, IsCompact compact →
      ∀ᶠ index in atTop, ∀ point ∈ compact, (𝓡∂ 3).IsInteriorPoint point →
        -data.laplacian (raw index) point = data.regularizedLaplacianSource (raw index) drift
          (fun other => scale index * regularizer other) (fun other => scale index * forcing other) point)
    (hneumann : ∀ compact : Set M, IsCompact compact →
      ∀ᶠ index in atTop, ∀ point : BoundaryPoint M, point.val ∈ compact →
        mvfderiv (I := 𝓡∂ 3) (raw index) point.val (data.boundaryUnitNormal.value point) = -scale index)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1) :
    ∃ bound : ScalarAnalyticPatchLabel data → ℝ,
      (∀ patch, 0 ≤ bound patch) ∧
      ∀ patch, ∀ᶠ index in atTop,
        ContDiffOn ℝ 1 (corrected index ∘ patch.coordinates.parametrization) patch.coordinates.target ∧
        (∀ point ∈ patch.coordinates.target,
          ‖scalarFirstJetWithin patch.coordinates.target
            (corrected index ∘ patch.coordinates.parametrization) point‖ ≤ bound patch) ∧
        ∀ first ∈ patch.coordinates.target, ∀ last ∈ patch.coordinates.target,
          dist (fderivWithin ℝ (corrected index ∘ patch.coordinates.parametrization) patch.coordinates.target first)
            (fderivWithin ℝ (corrected index ∘ patch.coordinates.parametrization) patch.coordinates.target last) ≤
              bound patch * dist first last ^ (1 / 2 : ℝ) := by
  have hpatch (patch : ScalarAnalyticPatchLabel data) :
      ∃ bound ≥ (0 : ℝ), ∀ᶠ index in atTop,
        ContDiffOn ℝ 1 (corrected index ∘ patch.coordinates.parametrization) patch.coordinates.target ∧
        (∀ point ∈ patch.coordinates.target,
          ‖scalarFirstJetWithin patch.coordinates.target
            (corrected index ∘ patch.coordinates.parametrization) point‖ ≤ bound) ∧
        ∀ first ∈ patch.coordinates.target, ∀ last ∈ patch.coordinates.target,
          dist (fderivWithin ℝ (corrected index ∘ patch.coordinates.parametrization) patch.coordinates.target first)
            (fderivWithin ℝ (corrected index ∘ patch.coordinates.parametrization) patch.coordinates.target last) ≤
              bound * dist first last ^ (1 / 2 : ℝ) := by
    obtain ⟨bound, hbound, hvaluePatch⟩ := hvalue patch.cutoffImage patch.cutoffImage_isCompact
    have hrawPatch := hraw patch.cutoffImage patch.cutoffImage_isCompact
    have hcorrectedPatch := hcorrected patch.cutoffImage patch.cutoffImage_isCompact
    have hequationPatch := hequation patch.cutoffImage patch.cutoffImage_isCompact
    rcases patch with interiorPatch | boundaryPatch
    · exact interiorPatch.exists_eventual_corrected_firstJet data drift regularizer forcing lift
        hdrift hregularizer hforcing hlift hregularizerNonzero raw corrected scale bound hbound
        hscale hrawPatch hvaluePatch hcorrectedPatch
        (hequationPatch.mono fun index hindex point hpoint =>
          hindex point hpoint (interiorPatch.cutoffImage_subset_interior hpoint))
    · have hequationBoundary : ∀ᶠ index in atTop,
          ∀ point ∈ tsupport boundaryPatch.cutoff, 0 < point 0 →
            -data.laplacian (raw index) (boundaryPatch.coordinates.parametrization point) =
              data.regularizedLaplacianSource (raw index) drift
                (fun other => scale index * regularizer other) (fun other => scale index * forcing other)
                (boundaryPatch.coordinates.parametrization point) := by
        filter_upwards [hequationPatch] with index hindex
        intro point hpoint hpositive
        have himage : boundaryPatch.coordinates.parametrization point ∈ boundaryPatch.cutoffImage := by
          refine ⟨point, ⟨hpoint, ?_⟩, rfl⟩
          rw [range_modelWithCornersEuclideanHalfSpace]
          exact hpositive.le
        exact hindex _ himage (boundaryPatch.parametrization_isInterior_of_positive hpoint hpositive)
      have hneumannBoundary : ∀ᶠ index in atTop, ∀ point : BoundaryPoint M,
          point.val ∈ (chartAt (EuclideanHalfSpace 3) boundaryPatch.center.val).source →
          (extChartAt (𝓡∂ 3) boundaryPatch.center.val) point.val ∈ tsupport boundaryPatch.cutoff →
            mvfderiv (I := 𝓡∂ 3) (raw index) point.val (data.boundaryUnitNormal.value point) = -scale index := by
        filter_upwards [hneumann boundaryPatch.cutoffImage boundaryPatch.cutoffImage_isCompact] with index hindex
        intro point hsource hsupport
        exact hindex point (boundaryPatch.cutoff_boundary_point_mem_image point hsource hsupport)
      exact boundaryPatch.exists_eventual_corrected_firstJet drift regularizer forcing lift
        hdrift hregularizer hforcing hlift hregularizerNonzero raw corrected scale bound hbound
        hscale hrawPatch hvaluePatch hcorrectedPatch hequationBoundary hneumannBoundary hliftNeumann
  choose bound hbound hestimate using hpatch
  exact ⟨bound, hbound, hestimate⟩

end ScalarAnalyticPatchLabel

namespace AsymptoticEnd

theorem exists_countable_corrected_firstJet_cover
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerNonzero : ∀ point, regularizer point ≠ 0)
    (raw corrected : ℕ → M → ℝ) (scale : ℕ → ℝ)
    (hscale : ∀ᶠ index in atTop, |scale index| ≤ 1 ∧ scale index ≠ 0)
    (hraw : ∀ compact : Set M, IsCompact compact →
      ∀ᶠ index in atTop, ∀ point ∈ compact, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (raw index) point)
    (hvalue : ∀ compact : Set M, IsCompact compact → ∃ bound ≥ (0 : ℝ),
      ∀ᶠ index in atTop, ∀ point ∈ compact, |raw index point| ≤ bound)
    (hcorrected : ∀ compact : Set M, IsCompact compact →
      ∀ᶠ index in atTop, ∀ point ∈ compact,
        corrected index =ᶠ[𝓝 point] fun other => raw index other - scale index * lift other)
    (hequation : ∀ compact : Set M, IsCompact compact →
      ∀ᶠ index in atTop, ∀ point ∈ compact, (𝓡∂ 3).IsInteriorPoint point →
        -data.laplacian (raw index) point = data.regularizedLaplacianSource (raw index) drift
          (fun other => scale index * regularizer other) (fun other => scale index * forcing other) point)
    (hneumann : ∀ compact : Set M, IsCompact compact →
      ∀ᶠ index in atTop, ∀ point : BoundaryPoint M, point.val ∈ compact →
        mvfderiv (I := 𝓡∂ 3) (raw index) point.val (data.boundaryUnitNormal.value point) = -scale index)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1) :
    ∃ centers : Set M, centers.Countable ∧ ∃ region : centers → Set SpatialPoint,
      (∀ patch, IsCompact (region patch)) ∧
      (∀ patch, Convex ℝ (region patch)) ∧
      (∀ patch, UniqueDiffOn ℝ (region patch)) ∧
      (∀ patch, region patch ⊆ (extChartAt (𝓡∂ 3) patch.val).target) ∧
      (∀ point, ∃ patch : centers,
        point ∈ (extChartAt (𝓡∂ 3) patch.val).source ∧
        region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) patch.val point)) ∧
      ∃ chartBound : centers → ℝ, ∀ patch, ∀ᶠ index in atTop,
        ContDiffOn ℝ 1 (corrected index ∘ (extChartAt (𝓡∂ 3) patch.val).symm) (region patch) ∧
        (∀ point ∈ region patch, ‖scalarFirstJetWithin (region patch)
          (corrected index ∘ (extChartAt (𝓡∂ 3) patch.val).symm) point‖ ≤ chartBound patch) ∧
        ∀ first ∈ region patch, ∀ last ∈ region patch,
          dist (fderivWithin ℝ (corrected index ∘ (extChartAt (𝓡∂ 3) patch.val).symm) (region patch) first)
            (fderivWithin ℝ (corrected index ∘ (extChartAt (𝓡∂ 3) patch.val).symm) (region patch) last) ≤
              chartBound patch * dist first last ^ (1 / 2 : ℝ) := by
  obtain ⟨analyticBound, hanalyticBound, hanalytic⟩ := ScalarAnalyticPatchLabel.exists_eventual_corrected_firstJet
    data drift regularizer forcing lift hdrift hregularizer hforcing hlift hregularizerNonzero
    raw corrected scale hscale hraw hvalue hcorrected hequation hneumann hliftNeumann
  obtain ⟨centers, hcountable, assigned, region, hcompact, hconvex, hunique,
      htarget, _hdomain, hchange, hmaps, hequal, hcover⟩ :=
    endChart.exists_countable_interior_sheared_coordinate_cover data
  obtain ⟨chartBound, hestimates⟩ := eventual_firstJet_estimates_of_assigned_analytic_patches
    (fun patch : centers => patch.val) assigned region
    (fun patch : ScalarAnalyticPatchLabel data => patch.coordinates.target)
    (fun patch => (assigned patch).coordinates.transition patch.val) hcompact hconvex hunique hchange hmaps
    corrected (fun index patch => corrected index ∘ patch.coordinates.parametrization) analyticBound
    (fun patch => Eventually.of_forall fun index => hequal patch (corrected index))
    (fun patch => (hanalytic patch).mono fun index hindex =>
      ⟨hindex.1, hanalyticBound patch, hindex.2.1, hindex.2.2⟩)
  exact ⟨centers, hcountable, region, hcompact, hconvex, hunique, htarget, hcover, chartBound, hestimates⟩

end AsymptoticEnd

end

end JSPPenrose
