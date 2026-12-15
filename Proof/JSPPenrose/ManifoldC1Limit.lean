module

public import JSPPenrose.CountableC1Compactness
public import JSPPenrose.EventualManifoldScalarLimit

/-!
The common first-jet subsequence on a countable coordinate cover defines
a global C1 scalar. Coordinate values and first derivatives converge
uniformly on each compact region. The intrinsic differential converges
at every point, including the original boundary.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem scalar_contMDiffAt_one_of_coordinate_region
    (function : M → ℝ) (center point : M)
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center).source)
    (region : Set SpatialPoint)
    (hneighborhood : region ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) center point))
    (hsmooth : ContDiffOn ℝ 1 (function ∘ (extChartAt (𝓡∂ 3) center).symm) region) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function point := by
  have hcoordinate : extChartAt (𝓡∂ 3) center point ∈ region :=
    mem_of_mem_nhdsWithin
      (extChartAt_target_subset_range center ((extChartAt (𝓡∂ 3) center).map_source hpoint))
      hneighborhood
  have hregular := (hsmooth _ hcoordinate).mono_of_mem_nhdsWithin hneighborhood
  apply (contMDiffAt_iff_source_of_mem_source
    (I := 𝓡∂ 3) (I' := 𝓘(ℝ, ℝ)) (by simpa only [extChartAt_source] using hpoint)).mpr
  exact hregular.contMDiffWithinAt

theorem exists_C1_manifold_limit_of_eventual_coordinate_bounds
    {I : Type*} [Countable I] (centers : I → M)
    (region : I → Set SpatialPoint)
    (hcompact : ∀ patch, IsCompact (region patch))
    (hconvex : ∀ patch, Convex ℝ (region patch))
    (hunique : ∀ patch, UniqueDiffOn ℝ (region patch))
    (hcover : ∀ point, ∃ patch,
      point ∈ (extChartAt (𝓡∂ 3) (centers patch)).source ∧
      region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) (centers patch) point))
    (sequence : ℕ → M → ℝ)
    (bound holder exponent : I → ℝ) (hexponent : ∀ patch, 0 < exponent patch)
    (heventual : ∀ patch, ∀ᶠ index in atTop,
      ContDiffOn ℝ 1 (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) ∧
      (∀ point ∈ region patch, ‖scalarFirstJetWithin (region patch)
        (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) point‖ ≤ bound patch) ∧
      ∀ first ∈ region patch, ∀ second ∈ region patch,
        dist (fderivWithin ℝ
            (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) first)
          (fderivWithin ℝ
            (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) second) ≤
          holder patch * dist first second ^ exponent patch) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 limit ∧
      (∀ point, Tendsto (fun index => sequence (subsequence index) point) atTop (𝓝 (limit point))) ∧
      ∀ patch,
        TendstoUniformlyOn
          (fun index => sequence (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
          (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) atTop (region patch) ∧
        TendstoUniformlyOn
          (fun index => fderivWithin ℝ
            (sequence (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
          (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
          atTop (region patch) := by
  obtain ⟨subsequence, hsubsequence, coordinates, hcoordinates⟩ :=
    exists_C1_convergent_coordinate_subsequence_of_eventual_holder region hcompact hconvex hunique
      (fun index patch => sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
      bound holder exponent hexponent heventual
  let limit : M → ℝ := fun point => limUnder atTop (fun index => sequence (subsequence index) point)
  have hequal (patch : I) : EqOn
      (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (coordinates patch) (region patch) := by
    intro point hpoint
    exact ((hcoordinates patch).2.1.tendsto_at hpoint).limUnder_eq
  have hregular (patch : I) : ContDiffOn ℝ 1
      (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) :=
    (hcoordinates patch).1.congr (fun point hpoint => hequal patch hpoint)
  have hpointwise (point : M) :
      Tendsto (fun index => sequence (subsequence index) point) atTop (𝓝 (limit point)) := by
    obtain ⟨patch, hsource, hneighborhood⟩ := hcover point
    have hpoint := mem_of_mem_nhdsWithin
      (extChartAt_target_subset_range (centers patch)
        ((extChartAt (𝓡∂ 3) (centers patch)).map_source hsource)) hneighborhood
    have h := (hcoordinates patch).2.1.tendsto_at hpoint
    have hident := hequal patch hpoint
    simp only [Function.comp_def, (extChartAt (𝓡∂ 3) (centers patch)).left_inv hsource] at h hident
    rwa [← hident] at h
  refine ⟨subsequence, hsubsequence, limit, ?_, hpointwise, ?_⟩
  · intro point
    obtain ⟨patch, hsource, hneighborhood⟩ := hcover point
    exact scalar_contMDiffAt_one_of_coordinate_region limit (centers patch) point hsource
      (region patch) hneighborhood (hregular patch)
  · intro patch
    have hfirstEqual : EqOn
        (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
        (fderivWithin ℝ (coordinates patch) (region patch)) (region patch) :=
      fun point hpoint => fderivWithin_congr' (hequal patch) hpoint
    exact ⟨(hcoordinates patch).2.1.congr_right (hequal patch).symm,
      (hcoordinates patch).2.2.congr_right hfirstEqual.symm⟩

theorem exists_intrinsic_C1_convergent_subsequence_of_eventual_holder
    {I : Type*} [Countable I] (data : SmoothInitialData M) (centers : I → M)
    (region : I → Set SpatialPoint)
    (hcompact : ∀ patch, IsCompact (region patch))
    (hconvex : ∀ patch, Convex ℝ (region patch))
    (hunique : ∀ patch, UniqueDiffOn ℝ (region patch))
    (htarget : ∀ patch, region patch ⊆ (extChartAt (𝓡∂ 3) (centers patch)).target)
    (hcover : ∀ point, ∃ patch,
      point ∈ (extChartAt (𝓡∂ 3) (centers patch)).source ∧
      region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) (centers patch) point))
    (sequence : ℕ → M → ℝ)
    (bound holder exponent : I → ℝ) (hexponent : ∀ patch, 0 < exponent patch)
    (heventual : ∀ patch, ∀ᶠ index in atTop,
      ContDiffOn ℝ 1 (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) ∧
      (∀ point ∈ region patch, ‖scalarFirstJetWithin (region patch)
        (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) point‖ ≤ bound patch) ∧
      ∀ first ∈ region patch, ∀ second ∈ region patch,
        dist (fderivWithin ℝ
            (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) first)
          (fderivWithin ℝ
            (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) second) ≤
          holder patch * dist first second ^ exponent patch) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 limit ∧
      TendstoLocallyUniformly (sequence ∘ subsequence) limit atTop ∧
      (∀ point, Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence (subsequence index)) point)
        atTop (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point))) ∧
      ∀ patch,
        TendstoUniformlyOn
          (fun index => sequence (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
          (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) atTop (region patch) ∧
        TendstoUniformlyOn
          (fun index => fderivWithin ℝ
            (sequence (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
          (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
          atTop (region patch) := by
  obtain ⟨subsequence, hsubsequence, limit, hregular, hpointwise, hcoordinates⟩ :=
    exists_C1_manifold_limit_of_eventual_coordinate_bounds centers region hcompact hconvex hunique
      hcover sequence bound holder exponent hexponent heventual
  have hlocalRegular (point : M) : ∀ᶠ index in atTop,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (sequence (subsequence index)) point := by
    obtain ⟨patch, hsource, hneighborhood⟩ := hcover point
    filter_upwards [hsubsequence.tendsto_atTop.eventually (heventual patch)] with index hindex
    exact scalar_contMDiffAt_one_of_coordinate_region (sequence (subsequence index))
      (centers patch) point hsource (region patch) hneighborhood hindex.1
  refine ⟨subsequence, hsubsequence, limit, hregular,
    locally_uniform_of_coordinate_limits centers region hcover (sequence ∘ subsequence) limit
      (fun patch => (hcoordinates patch).1), ?_, hcoordinates⟩
  intro point
  obtain ⟨patch, hsource, hneighborhood⟩ := hcover point
  have hpoint := mem_of_mem_nhdsWithin
    (extChartAt_target_subset_range (centers patch)
      ((extChartAt (𝓡∂ 3) (centers patch)).map_source hsource)) hneighborhood
  have h := intrinsicDifferential_tendsto_of_eventual_coordinate_derivative data (centers patch)
    (sequence ∘ subsequence) limit (htarget patch hpoint)
    ((hlocalRegular ((extChartAt (𝓡∂ 3) (centers patch)).symm
      (extChartAt (𝓡∂ 3) (centers patch) point))).mono
      (fun index hindex => hindex.mdifferentiableAt (by norm_num)))
    (hregular.mdifferentiableAt (by norm_num))
    ((htarget patch).trans (extChartAt_target_subset_range (centers patch)))
    (hunique patch _ hpoint) ((hcoordinates patch).2.tendsto_at hpoint)
  convert h using 1 <;> rw [(extChartAt (𝓡∂ 3) (centers patch)).left_inv hsource]
  rfl

end

end JSPPenrose
