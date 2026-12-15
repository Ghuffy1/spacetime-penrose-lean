module

public import JSPPenrose.CompactCoordinateCover
public import JSPPenrose.CoordinateFirstJetTransfer

/-!
Countable compact convex coordinate regions subordinate to prescribed
analytic neighborhoods. Each selected region remains a closed Euclidean
ball intersected with the model half-space and maps into its assigned
analytic patch. A fixed coordinate change then transfers the analytic
first-jet estimates to these regions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Metric Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem exists_compact_coordinate_radius_subordinate
    (center : M) (neighborhood : Set M) (hneighborhood : neighborhood ∈ 𝓝 center) :
    ∃ radius > (0 : ℝ),
      closedBall (extChartAt (𝓡∂ 3) center center) radius ∩ range (𝓡∂ 3) ⊆
        (extChartAt (𝓡∂ 3) center).target ∧
      MapsTo (extChartAt (𝓡∂ 3) center).symm
        (closedBall (extChartAt (𝓡∂ 3) center center) radius ∩ range (𝓡∂ 3)) neighborhood := by
  have hpreimage : (extChartAt (𝓡∂ 3) center).symm ⁻¹' neighborhood ∈
      𝓝 ((extChartAt (𝓡∂ 3) center) center) := by
    have h := (continuousAt_extChartAt_symm (I := 𝓡∂ 3) center).preimage_mem_nhds
      (t := neighborhood) (by
        simpa only [(extChartAt (𝓡∂ 3) center).left_inv (mem_extChartAt_source center)]
          using hneighborhood)
    exact h
  have htarget : (extChartAt (𝓡∂ 3) center).target ∩
      (extChartAt (𝓡∂ 3) center).symm ⁻¹' neighborhood ∈
      𝓝[range (𝓡∂ 3)] ((extChartAt (𝓡∂ 3) center) center) :=
    inter_mem (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 3) center)
      (mem_nhdsWithin_of_mem_nhds hpreimage)
  obtain ⟨radius, hradius, hsubset⟩ :=
    (nhdsWithin_hasBasis Metric.nhds_basis_closedBall (range (𝓡∂ 3))).mem_iff.mp htarget
  exact ⟨radius, hradius, fun _ hpoint => (hsubset hpoint).1,
    fun _ hpoint => (hsubset hpoint).2⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem exists_countable_compact_convex_coordinate_cover_subordinate
    [SigmaCompactSpace M] (neighborhood : M → Set M)
    (hneighborhood : ∀ center, neighborhood center ∈ 𝓝 center) :
    ∃ centers : Set M, centers.Countable ∧ ∃ radius : centers → ℝ,
      (∀ patch, 0 < radius patch) ∧
      let region := fun patch : centers =>
        closedBall (extChartAt (𝓡∂ 3) patch.val patch.val) (radius patch) ∩ range (𝓡∂ 3)
      (∀ patch, IsCompact (region patch)) ∧
      (∀ patch, Convex ℝ (region patch)) ∧
      (∀ patch, UniqueDiffOn ℝ (region patch)) ∧
      (∀ patch, region patch ⊆ (extChartAt (𝓡∂ 3) patch.val).target) ∧
      (∀ patch, MapsTo (extChartAt (𝓡∂ 3) patch.val).symm
        (region patch) (neighborhood patch.val)) ∧
      ∀ point, ∃ patch : centers,
        point ∈ (extChartAt (𝓡∂ 3) patch.val).source ∧
        region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) patch.val point) ∧
        point ∈ neighborhood patch.val := by
  choose radius hradius htarget hmaps using
    fun center => exists_compact_coordinate_radius_subordinate center (neighborhood center) (hneighborhood center)
  let localRegion (center : M) : Set M :=
    (extChartAt (𝓡∂ 3) center).source ∩
      (extChartAt (𝓡∂ 3) center) ⁻¹' ball (extChartAt (𝓡∂ 3) center center) (radius center)
  have hlocalRegion (center : M) : localRegion center ∈ 𝓝 center :=
    inter_mem (extChartAt_source_mem_nhds center)
      ((continuousAt_extChartAt center).preimage_mem_nhds (ball_mem_nhds _ (hradius center)))
  obtain ⟨centers, hcountable, hcover⟩ := countable_cover_nhds_of_sigmaCompact hlocalRegion
  refine ⟨centers, hcountable, fun patch => radius patch.val, fun patch => hradius patch.val, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro patch
    exact (isCompact_closedBall _ _).inter_right (𝓡∂ 3).isClosed_range
  · intro patch
    exact (convex_closedBall _ _).inter (𝓡∂ 3).convex_range
  · intro patch
    exact uniqueDiffOn_closedBall_inter_halfSpace
      (extChartAt_target_subset_range patch.val (mem_extChartAt_target patch.val)) (hradius patch.val)
  · exact fun patch => htarget patch.val
  · exact fun patch => hmaps patch.val
  · intro point
    have hcovered : point ∈ ⋃ center ∈ centers, localRegion center := by
      rw [hcover]
      exact mem_univ point
    obtain ⟨center, hcenter, hpoint⟩ := mem_iUnion₂.mp hcovered
    have hcoordinateRange : extChartAt (𝓡∂ 3) center point ∈ range (𝓡∂ 3) :=
      extChartAt_target_subset_range center ((extChartAt (𝓡∂ 3) center).map_source hpoint.1)
    refine ⟨⟨center, hcenter⟩, hpoint.1,
      inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hpoint.2))
        self_mem_nhdsWithin, ?_⟩
    have h := hmaps center ⟨ball_subset_closedBall hpoint.2, hcoordinateRange⟩
    simpa only [(extChartAt (𝓡∂ 3) center).left_inv hpoint.1] using h

namespace AsymptoticEnd

theorem exists_countable_coordinate_cover_subordinate_to_analytic_patches
    (endChart : AsymptoticEnd M) {P : Type*} (analyticDomain : P → Set M)
    (hopen : ∀ patch, IsOpen (analyticDomain patch))
    (hcover : ∀ point, ∃ patch, point ∈ analyticDomain patch) :
    ∃ centers : Set M, centers.Countable ∧ ∃ assigned : centers → P,
      ∃ radius : centers → ℝ, (∀ patch, 0 < radius patch) ∧
      let region := fun patch : centers =>
        closedBall (extChartAt (𝓡∂ 3) patch.val patch.val) (radius patch) ∩ range (𝓡∂ 3)
      (∀ patch, IsCompact (region patch)) ∧
      (∀ patch, Convex ℝ (region patch)) ∧
      (∀ patch, UniqueDiffOn ℝ (region patch)) ∧
      (∀ patch, region patch ⊆ (extChartAt (𝓡∂ 3) patch.val).target) ∧
      (∀ patch, MapsTo (extChartAt (𝓡∂ 3) patch.val).symm
        (region patch) (analyticDomain (assigned patch))) ∧
      ∀ point, ∃ patch : centers,
        point ∈ (extChartAt (𝓡∂ 3) patch.val).source ∧
        region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) patch.val point) := by
  choose assigned hassigned using hcover
  let : SigmaCompactSpace M := endChart.sigmaCompactSpace
  obtain ⟨centers, hcountable, radius, hradius, hcompact, hconvex, hunique, htarget, hmaps, hlocalCover⟩ :=
    exists_countable_compact_convex_coordinate_cover_subordinate
      (fun point => analyticDomain (assigned point))
      (fun point => (hopen (assigned point)).mem_nhds (hassigned point))
  refine ⟨centers, hcountable, fun patch => assigned patch.val, radius, hradius,
    hcompact, hconvex, hunique, htarget, hmaps, ?_⟩
  intro point
  obtain ⟨patch, hsource, hregion, _⟩ := hlocalCover point
  exact ⟨patch, hsource, hregion⟩

end AsymptoticEnd

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem coordinate_regions_map_to_assigned_analytic_target
    {I P : Type*} (centers : I → M) (assigned : I → P)
    (region : I → Set SpatialPoint) (analyticDomain : P → Set M)
    (analyticCoordinate : P → M → SpatialPoint) (analyticTarget : P → Set SpatialPoint)
    (hregions : ∀ patch, MapsTo (extChartAt (𝓡∂ 3) (centers patch)).symm
      (region patch) (analyticDomain (assigned patch)))
    (hanalytic : ∀ patch, MapsTo (analyticCoordinate patch) (analyticDomain patch) (analyticTarget patch)) :
    ∀ patch, MapsTo
      (analyticCoordinate (assigned patch) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
      (region patch) (analyticTarget (assigned patch)) := by
  intro patch point hpoint
  exact hanalytic (assigned patch) (hregions patch hpoint)

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem eventual_firstJet_estimates_of_assigned_analytic_patches
    {I P : Type*} (centers : I → M) (assigned : I → P)
    (region : I → Set SpatialPoint) (target : P → Set SpatialPoint)
    (change : I → SpatialPoint → SpatialPoint)
    (hcompact : ∀ patch, IsCompact (region patch))
    (hconvex : ∀ patch, Convex ℝ (region patch))
    (hunique : ∀ patch, UniqueDiffOn ℝ (region patch))
    (hchange : ∀ patch, ContDiffOn ℝ 2 (change patch) (region patch))
    (hmaps : ∀ patch, MapsTo (change patch) (region patch) (target (assigned patch)))
    (sequence : ℕ → M → ℝ) (analyticSequence : ℕ → P → SpatialPoint → ℝ)
    (bound : P → ℝ)
    (hequal : ∀ patch, ∀ᶠ index in atTop, EqOn
      (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
      (analyticSequence index (assigned patch) ∘ change patch) (region patch))
    (hestimates : ∀ analyticPatch, ∀ᶠ index in atTop,
      ContDiffOn ℝ 1 (analyticSequence index analyticPatch) (target analyticPatch) ∧
      0 ≤ bound analyticPatch ∧
      (∀ point ∈ target analyticPatch,
        ‖scalarFirstJetWithin (target analyticPatch) (analyticSequence index analyticPatch) point‖ ≤
          bound analyticPatch) ∧
      ∀ first ∈ target analyticPatch, ∀ last ∈ target analyticPatch,
        dist (fderivWithin ℝ (analyticSequence index analyticPatch) (target analyticPatch) first)
          (fderivWithin ℝ (analyticSequence index analyticPatch) (target analyticPatch) last) ≤
          bound analyticPatch * dist first last ^ (1 / 2 : ℝ)) :
    ∃ chartBound : I → ℝ, ∀ patch, ∀ᶠ index in atTop,
      ContDiffOn ℝ 1 (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) ∧
      (∀ point ∈ region patch, ‖scalarFirstJetWithin (region patch)
        (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) point‖ ≤ chartBound patch) ∧
      ∀ first ∈ region patch, ∀ last ∈ region patch,
        dist (fderivWithin ℝ
            (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) first)
          (fderivWithin ℝ
            (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) last) ≤
          chartBound patch * dist first last ^ (1 / 2 : ℝ) := by
  choose constant _hconstant htransfer using fun patch =>
    exists_uniform_firstJet_transfer (region patch) (target (assigned patch))
      (hcompact patch) (hconvex patch) (hunique patch) (change patch) (hchange patch) (hmaps patch)
  refine ⟨fun patch => constant patch * bound (assigned patch), ?_⟩
  intro patch
  filter_upwards [hequal patch, hestimates (assigned patch)] with index hequal hestimate
  obtain ⟨hsmooth, hbound, hholder⟩ := htransfer patch (analyticSequence index (assigned patch))
    hestimate.1 (bound (assigned patch)) hestimate.2.1 hestimate.2.2.1 hestimate.2.2.2
  refine ⟨hsmooth.congr hequal, ?_, ?_⟩
  · intro point hpoint
    have hderivative : fderivWithin ℝ
        (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) point =
        fderivWithin ℝ (analyticSequence index (assigned patch) ∘ change patch) (region patch) point :=
      fderivWithin_congr' hequal hpoint
    change max ‖sequence index ((extChartAt (𝓡∂ 3) (centers patch)).symm point)‖
      ‖fderivWithin ℝ (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
        (region patch) point‖ ≤ _
    rw [hderivative]
    have hvalue : sequence index ((extChartAt (𝓡∂ 3) (centers patch)).symm point) =
        analyticSequence index (assigned patch) (change patch point) := by
      simpa only [Function.comp_def] using hequal hpoint
    rw [hvalue]
    exact hbound point hpoint
  · intro first hfirst last hlast
    have hfirstDerivative : fderivWithin ℝ
        (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) first =
        fderivWithin ℝ (analyticSequence index (assigned patch) ∘ change patch) (region patch) first :=
      fderivWithin_congr' hequal hfirst
    have hlastDerivative : fderivWithin ℝ
        (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) last =
        fderivWithin ℝ (analyticSequence index (assigned patch) ∘ change patch) (region patch) last :=
      fderivWithin_congr' hequal hlast
    rw [hfirstDerivative, hlastDerivative]
    exact hholder first hfirst last hlast

end

end JSPPenrose
