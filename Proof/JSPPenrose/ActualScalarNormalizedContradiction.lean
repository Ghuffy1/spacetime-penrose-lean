module

public import JSPPenrose.AnalyticPatchFirstJet
public import JSPPenrose.RegionalC1NormalizedContradiction

/-!
Local estimates for the actual scalar equation give the countable
first-jet bounds used by the normalized contradiction. All approximation
data hold simultaneously on each compact subset of the exhaustion.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [PreconnectedSpace M] [NoncompactSpace M]

theorem no_compactly_normalized_scalar_exhaustion
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (coefficient regularizer forcing lift : M → ℝ)
    (hcoefficient : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerNonzero : ∀ point, regularizer point ≠ 0)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1)
    (domain : ℕ → Set M) (raw : ℕ → M → ℝ) (scale : ℕ → ℝ)
    (hcofinal : ∀ compact : Set M, IsCompact compact →
      ∀ᶠ index in atTop, compact ⊆ interior (domain index))
    (hscale : Tendsto scale atTop (𝓝 0))
    (hscaleBound : ∀ᶠ index in atTop, |scale index| ≤ 1 ∧ scale index ≠ 0)
    (hregular : ∀ compact : Set M, IsCompact compact → ∀ᶠ index in atTop,
      ∀ point ∈ compact, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (raw index) point)
    (hequation : ∀ compact : Set M, IsCompact compact → ∀ᶠ index in atTop,
      ∀ point ∈ compact, (𝓡∂ 3).IsInteriorPoint point →
        -data.laplacian (raw index) point =
          data.regularizedLaplacianSource (raw index) coefficient
            (fun other => scale index * regularizer other)
            (fun other => scale index * forcing other) point)
    (hneumann : ∀ compact : Set M, IsCompact compact → ∀ᶠ index in atTop,
      ∀ point : BoundaryPoint M, point.val ∈ compact →
        mvfderiv (I := 𝓡∂ 3) (raw index) point.val (data.boundaryUnitNormal.value point) = -scale index)
    (tailBound : M → ℝ) (htailContinuous : Continuous tailBound)
    (htailCompact : ∀ compact : Set M, IsCompact compact → ∀ᶠ index in atTop,
      ∀ point ∈ compact, |raw index point| ≤ tailBound point)
    (htailDecay : Tendsto tailBound (cocompact M) (𝓝 0))
    (normalizationRegion : Set M) (hnormalizationCompact : IsCompact normalizationRegion)
    (hnormalized : ∀ᶠ index in atTop,
      ∃ point ∈ normalizationRegion ∩ domain index, |raw index point| = 1) : False := by
  let corrected := fun index point => raw index point - scale index * lift point
  have htail (point : M) : ∀ᶠ index in atTop, |raw index point| ≤ tailBound point := by
    filter_upwards [htailCompact {point} isCompact_singleton] with index hindex
    exact hindex point (mem_singleton point)
  have hvalue (compact : Set M) (hcompact : IsCompact compact) : ∃ bound ≥ (0 : ℝ),
      ∀ᶠ index in atTop, ∀ point ∈ compact, |raw index point| ≤ bound := by
    obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn htailContinuous.continuousOn
    refine ⟨max 0 bound, le_max_left _ _, ?_⟩
    filter_upwards [htailCompact compact hcompact] with index hindex
    intro point hpoint
    have htailBound : |tailBound point| ≤ bound := by
      simpa only [Real.norm_eq_abs] using hbound point hpoint
    exact (hindex point hpoint).trans ((le_abs_self _).trans
      (htailBound.trans (le_max_right _ _)))
  have hcorrected (compact : Set M) (_hcompact : IsCompact compact) :
      ∀ᶠ index in atTop, ∀ point ∈ compact,
        corrected index =ᶠ[𝓝 point] fun other => raw index other - scale index * lift other :=
    Eventually.of_forall fun _ _ _ => EventuallyEq.rfl
  obtain ⟨centers, hcountable, region, hcompact, hconvex, hunique, htarget, hcover, bound, hestimates⟩ :=
    endChart.exists_countable_corrected_firstJet_cover data coefficient regularizer forcing lift
      hcoefficient hregularizer hforcing hlift hregularizerNonzero raw corrected scale hscaleBound
      hregular hvalue hcorrected hequation hneumann hliftNeumann
  let : Countable centers := hcountable.to_subtype
  have hpointDomain (point : M) : ∀ᶠ index in atTop, point ∈ interior (domain index) := by
    filter_upwards [hcofinal {point} isCompact_singleton] with index hindex
    exact hindex (mem_singleton point)
  have hpatchDomain (patch : centers) : ∀ᶠ index in atTop,
      ∀ point ∈ region patch, (extChartAt (𝓡∂ 3) patch.val).symm point ∈ domain index := by
    have himage : IsCompact ((extChartAt (𝓡∂ 3) patch.val).symm '' region patch) :=
      (hcompact patch).image_of_continuousOn ((continuousOn_extChartAt_symm patch.val).mono (htarget patch))
    filter_upwards [hcofinal _ himage] with index hindex
    intro point hpoint
    exact interior_subset (hindex ⟨point, hpoint, rfl⟩)
  apply no_normalized_lifted_exhaustion_of_actual_equations data (fun patch : centers => patch.val)
    region hcompact hconvex hunique htarget hcover domain raw corrected lift hlift scale hscale
    (fun _ _ _ => by dsimp only [corrected]; ring) hpointDomain hpatchDomain bound bound hestimates
    tailBound htail htailDecay normalizationRegion hnormalizationCompact hnormalized
    coefficient regularizer forcing hcoefficient.continuous hregularizer.continuous hforcing.continuous
    hliftNeumann hregular hequation hneumann

end

end JSPPenrose
