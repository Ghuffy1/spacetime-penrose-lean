module

public import JSPPenrose.LiftedExhaustionC1
public import JSPPenrose.GlobalWeakMaximumC1

/-!
Compact normalization is incompatible with a decaying C1 weak limit whose
local homogeneous weak models have been constructed. The final theorem
assembles the existing lifted-exhaustion extraction. Its model-reconstruction
hypothesis is explicit and must be proved from the local equations before
this reduction applies to a scalar solution sequence.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

theorem no_compact_normalization_of_zeroExtended_weak_limit
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [PreconnectedSpace X] [NoncompactSpace X]
    {domain : ℕ → Set X} {sequence : ℕ → X → ℝ}
    {subsequence : ℕ → ℕ} (hsubsequence : StrictMono subsequence)
    {limit : X → ℝ} (hcontinuous : Continuous limit)
    (hconvergence : TendstoLocallyUniformly
      (fun index => zeroExtendedNormalize (domain (subsequence index))
        (sequence (subsequence index)) 1) limit atTop)
    (hmodels : ∀ point, ∃ model : WeakComparison.LocalWeakCoordinateModel limit point,
      model.source = 0)
    (hdecay : Tendsto limit (cocompact X) (𝓝 0))
    (compact : Set X) (hcompact : IsCompact compact)
    (hnormalized : ∀ᶠ index in atTop, ∃ point ∈ compact ∩ domain index,
      |sequence index point| = 1) : False := by
  obtain ⟨point, _, hvalue⟩ := compact_normalization_of_zeroExtended_limit
    hsubsequence hcontinuous hconvergence compact hcompact 1 hnormalized
  have hzero := WeakComparison.zero_of_homogeneous_local_weak_coordinate_models_tendsto_zero
    hcontinuous hmodels hdecay point
  rw [hzero, abs_zero] at hvalue
  exact zero_ne_one hvalue

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem no_normalized_lifted_exhaustion_with_weak_models
    {I : Type*} [Countable I] [PreconnectedSpace M] [NoncompactSpace M] (data : SmoothInitialData M) (centers : I → M)
    (region : I → Set SpatialPoint)
    (hcompact : ∀ patch, IsCompact (region patch))
    (hconvex : ∀ patch, Convex ℝ (region patch))
    (hunique : ∀ patch, UniqueDiffOn ℝ (region patch))
    (htarget : ∀ patch, region patch ⊆ (extChartAt (𝓡∂ 3) (centers patch)).target)
    (hcover : ∀ point, ∃ patch,
      point ∈ (extChartAt (𝓡∂ 3) (centers patch)).source ∧
      region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) (centers patch) point))
    (domain : ℕ → Set M) (raw corrected : ℕ → M → ℝ)
    (lift : M → ℝ) (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 lift)
    (hliftCoordinate : ∀ patch, ContDiffOn ℝ 1
      (lift ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop (𝓝 0))
    (hrelation : ∀ index point, point ∈ domain index →
      raw index point = corrected index point + scale index * lift point)
    (hpointDomain : ∀ point, ∀ᶠ index in atTop, point ∈ interior (domain index))
    (hpatchDomain : ∀ patch, ∀ᶠ index in atTop, ∀ point ∈ region patch,
      (extChartAt (𝓡∂ 3) (centers patch)).symm point ∈ domain index)
    (bound holder : I → ℝ)
    (heventual : ∀ patch, ∀ᶠ index in atTop,
      ContDiffOn ℝ 1 (corrected index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) ∧
      (∀ point ∈ region patch, ‖scalarFirstJetWithin (region patch)
        (corrected index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) point‖ ≤ bound patch) ∧
      ∀ first ∈ region patch, ∀ last ∈ region patch,
        dist (fderivWithin ℝ
            (corrected index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) first)
          (fderivWithin ℝ
            (corrected index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) last) ≤
          holder patch * dist first last ^ (1 / 2 : ℝ))
    (datum : BoundaryPoint M → ℝ)
    (hneumann : ∀ point : BoundaryPoint M, ∀ᶠ index in atTop,
      mvfderiv (I := 𝓡∂ 3) (raw index) point.val (data.boundaryUnitNormal.value point) =
        scale index * datum point)
    (tailBound : M → ℝ)
    (htail : ∀ point, ∀ᶠ index in atTop, |raw index point| ≤ tailBound point)
    (htailDecay : Tendsto tailBound (cocompact M) (𝓝 0))
    (compact : Set M) (hcompactNormalization : IsCompact compact)
    (hnormalized : ∀ᶠ index in atTop, ∃ point ∈ compact ∩ domain index,
      |raw index point| = 1)
    (hmodels : ∀ (subsequence : ℕ → ℕ), StrictMono subsequence → ∀ (limit : M → ℝ),
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 limit →
      (∀ patch,
        TendstoUniformlyOn
          (fun index => raw (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
          (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) atTop (region patch) ∧
        TendstoUniformlyOn
          (fun index => fderivWithin ℝ
            (raw (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
          (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
          atTop (region patch)) →
      (∀ point : BoundaryPoint M,
        mvfderiv (I := 𝓡∂ 3) limit point.val (data.boundaryUnitNormal.value point) = 0) →
      ∀ point, ∃ model : WeakComparison.LocalWeakCoordinateModel limit point,
        model.source = 0) : False := by
  have hchartCover : (⋃ (center) (_ : center ∈ range centers),
      (chartAt (EuclideanHalfSpace 3) center).source) = univ := by
    apply eq_univ_of_forall
    intro point
    obtain ⟨patch, hsource, _⟩ := hcover point
    refine mem_iUnion.mpr ⟨centers patch, mem_iUnion.mpr ⟨mem_range_self patch, ?_⟩⟩
    simpa only [extChartAt_source] using hsource
  let : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_countable_cover
    (EuclideanHalfSpace 3) hchartCover (countable_range centers)
  obtain ⟨subsequence, hsubsequence, limit, hregular, hlocal, _, hcoordinate, hnormal, hdecay⟩ :=
    exists_C1_limit_of_lifted_exhaustion data centers region hcompact hconvex hunique htarget
      hcover domain raw corrected lift hlift hliftCoordinate scale hscale hrelation hpointDomain
      hpatchDomain bound holder heventual datum hneumann tailBound htail htailDecay
  exact no_compact_normalization_of_zeroExtended_weak_limit hsubsequence hregular.continuous
    hlocal (hmodels subsequence hsubsequence limit hregular hcoordinate hnormal) hdecay
    compact hcompactNormalization hnormalized

end

end JSPPenrose
