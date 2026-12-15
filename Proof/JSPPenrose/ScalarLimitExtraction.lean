module

public import JSPPenrose.ManifoldScalarLimit
public import JSPPenrose.HessianDerivativeLimit
public import JSPPenrose.ScalarLimitNormalization
public import JSPPenrose.NormalizedScalarEquation

/-!
Local C2 coordinate convergence gives intrinsic derivative and Hessian
convergence. Scalar convergence is locally uniform, so normalizations
on fixed compact sets persist. The extraction still requires the stated
uniform coordinate bounds and equicontinuity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

theorem second_fderivWithin_eq_of_mem_nhds
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {function : E → F} {region : Set E} {point : E} (hregion : region ∈ 𝓝 point) :
    fderivWithin ℝ (fderivWithin ℝ function region) region point =
      fderiv ℝ (fderiv ℝ function) point := by
  rw [fderivWithin_of_mem_nhds hregion]
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [eventually_mem_nhds_iff.mpr hregion] with other hother
  exact fderivWithin_of_mem_nhds hother

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem locally_uniform_of_coordinate_limits
    {I : Type*} (centers : I → M) (region : I → Set SpatialPoint)
    (hcover : ∀ point, ∃ patch,
      point ∈ (extChartAt (𝓡∂ 3) (centers patch)).source ∧
      region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) (centers patch) point))
    (sequence : ℕ → M → ℝ) (limit : M → ℝ)
    (hconverges : ∀ patch, TendstoUniformlyOn
      (fun index => sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
      (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) atTop (region patch)) :
    TendstoLocallyUniformly sequence limit atTop := by
  intro entourage hentourage point
  obtain ⟨patch, hsource, hneighborhood⟩ := hcover point
  have hpreimage : (extChartAt (𝓡∂ 3) (centers patch)) ⁻¹' region patch ∈ 𝓝 point := by
    change region patch ∈ Filter.map (extChartAt (𝓡∂ 3) (centers patch)) (𝓝 point)
    rwa [map_extChartAt_nhds' hsource]
  refine ⟨(extChartAt (𝓡∂ 3) (centers patch)).source ∩
    (extChartAt (𝓡∂ 3) (centers patch)) ⁻¹' region patch,
    inter_mem (extChartAt_source_mem_nhds' hsource) hpreimage, ?_⟩
  filter_upwards [hconverges patch entourage hentourage] with index hindex
  intro other hother
  have h := hindex _ hother.2
  simpa only [Function.comp_def, (extChartAt (𝓡∂ 3) (centers patch)).left_inv hother.1] using h

theorem exists_intrinsic_C2_convergent_subsequence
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
    (hsmooth : ∀ index, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index))
    (hcoordinateSmooth : ∀ index patch, ContDiffOn ℝ 2
      (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
    (hequicontinuous : ∀ patch, Equicontinuous
      (fun index (point : region patch) => scalarJetWithin (region patch)
        (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) point))
    (bound : I → ℝ) (hbound : ∀ index patch point, point ∈ region patch →
      ‖scalarJetWithin (region patch)
        (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) point‖ ≤ bound patch) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 limit ∧
      TendstoLocallyUniformly (sequence ∘ subsequence) limit atTop ∧
      (∀ point, Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence (subsequence index)) point)
        atTop (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point))) ∧
      (∀ point ∈ (𝓡∂ 3).interior M,
        Tendsto (fun index => data.hessianTensor (sequence (subsequence index)) point)
          atTop (𝓝 (data.hessianTensor limit point))) := by
  obtain ⟨subsequence, hsubsequence, limit, hregular, hpointwise, hcoordinates⟩ :=
    exists_C2_manifold_limit_of_coordinate_bounds centers region hcompact hconvex hunique
      hcover sequence hcoordinateSmooth hequicontinuous bound hbound
  refine ⟨subsequence, hsubsequence, limit, hregular,
    locally_uniform_of_coordinate_limits centers region hcover (sequence ∘ subsequence) limit
      (fun patch => (hcoordinates patch).1), ?_, ?_⟩
  · intro point
    obtain ⟨patch, hsource, hneighborhood⟩ := hcover point
    have hpoint := mem_of_mem_nhdsWithin
      (extChartAt_target_subset_range (centers patch)
        ((extChartAt (𝓡∂ 3) (centers patch)).map_source hsource)) hneighborhood
    have h := intrinsicDifferential_tendsto_of_coordinate_derivative data (centers patch)
      (sequence ∘ subsequence) limit (htarget patch hpoint)
      (fun index => (hsmooth (subsequence index)).mdifferentiableAt (by norm_num))
      (hregular.mdifferentiableAt (by norm_num))
      ((htarget patch).trans (extChartAt_target_subset_range (centers patch)))
      (hunique patch _ hpoint) ((hcoordinates patch).2.1.tendsto_at hpoint)
    convert h using 1 <;> rw [(extChartAt (𝓡∂ 3) (centers patch)).left_inv hsource]
    rfl
  · intro point hinterior
    obtain ⟨patch, hsource, hneighborhood⟩ := hcover point
    let coordinate := extChartAt (𝓡∂ 3) (centers patch) point
    have hchartInterior : coordinate ∈ interior (extChartAt (𝓡∂ 3) (centers patch)).target := by
      exact ((𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas (by simp : (∞ : ℕ∞ω) ≠ 0)
        (chart_mem_atlas (EuclideanHalfSpace 3) (centers patch))
        (by simpa only [extChartAt_source] using hsource)).mp hinterior
    have hrange : range (𝓡∂ 3) ∈ 𝓝 coordinate :=
      mem_of_superset (mem_interior_iff_mem_nhds.mp hchartInterior)
        (extChartAt_target_subset_range (centers patch))
    have hregion : region patch ∈ 𝓝 coordinate := by
      rwa [nhdsWithin_eq_nhds.mpr hrange] at hneighborhood
    have hpoint : coordinate ∈ region patch := mem_of_mem_nhds hregion
    have hfirstEq (function : M → ℝ) :
        fderivWithin ℝ (function ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) coordinate =
          fderiv ℝ (function ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) coordinate :=
      fderivWithin_of_mem_nhds hregion
    have hsecondEq (function : M → ℝ) :
        fderivWithin ℝ (fderivWithin ℝ
          (function ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch)) (region patch) coordinate =
          fderiv ℝ (fderiv ℝ (function ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)) coordinate :=
      second_fderivWithin_eq_of_mem_nhds hregion
    have hfirst := (hcoordinates patch).2.1.tendsto_at hpoint
    have hsecond := (hcoordinates patch).2.2.tendsto_at hpoint
    simp only [hfirstEq] at hfirst
    simp only [hsecondEq] at hsecond
    have h := (interiorSmoothCoordinateChart (centers patch)).hessian_tendsto_of_coordinate_tendsto
      data (sequence ∘ subsequence) limit (fun index => hsmooth (subsequence index)) hregular
      (show coordinate ∈ (interiorSmoothCoordinateChart (centers patch)).chart.target by
        simpa only [interiorSmoothCoordinateChart, interiorEuclideanChart_target] using hchartInterior)
      hfirst hsecond
    change Tendsto (fun index => data.hessianTensor (sequence (subsequence index))
      ((extChartAt (𝓡∂ 3) (centers patch)).symm
        (extChartAt (𝓡∂ 3) (centers patch) point))) atTop
      (𝓝 (data.hessianTensor limit ((extChartAt (𝓡∂ 3) (centers patch)).symm
        (extChartAt (𝓡∂ 3) (centers patch) point)))) at h
    convert h using 1 <;> rw [(extChartAt (𝓡∂ 3) (centers patch)).left_inv hsource]

theorem exists_intrinsic_C2_convergent_subsequence_of_holder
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
    (hsmooth : ∀ index, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index))
    (bound holder exponent : I → ℝ) (hexponent : ∀ patch, 0 < exponent patch)
    (hbound : ∀ index patch point, point ∈ region patch →
      ‖scalarJetWithin (region patch)
        (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) point‖ ≤ bound patch)
    (hholder : ∀ index patch first, first ∈ region patch → ∀ second, second ∈ region patch →
      dist (fderivWithin ℝ (fderivWithin ℝ
          (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch)) (region patch) first)
        (fderivWithin ℝ (fderivWithin ℝ
          (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch)) (region patch) second) ≤
        holder patch * dist first second ^ exponent patch) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 limit ∧
      TendstoLocallyUniformly (sequence ∘ subsequence) limit atTop ∧
      (∀ point, Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence (subsequence index)) point)
        atTop (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point))) ∧
      (∀ point ∈ (𝓡∂ 3).interior M,
        Tendsto (fun index => data.hessianTensor (sequence (subsequence index)) point)
          atTop (𝓝 (data.hessianTensor limit point))) := by
  have hcoordinate (index : ℕ) (patch : I) : ContDiffOn ℝ 2
      (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) := by
    have hinverse : ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) 2
        (extChartAt (𝓡∂ 3) (centers patch)).symm (region patch) :=
      (contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := 2) (centers patch)).mono (htarget patch)
    exact ((hsmooth index).comp_contMDiffOn hinverse).contDiffOn
  exact exists_intrinsic_C2_convergent_subsequence data centers region hcompact hconvex hunique htarget
    hcover sequence hsmooth hcoordinate
    (fun patch => scalarJetWithin_equicontinuous_of_holder (hconvex patch) (hunique patch)
      (fun index => sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
      (fun index => hcoordinate index patch) (bound patch) (holder patch) (exponent patch)
      (hexponent patch) (fun index => hbound index patch) (fun index => hholder index patch)) bound hbound

theorem no_normalized_sequence_with_uniform_coordinate_bounds
    {I : Type*} [Countable I]
    [PreconnectedSpace M] [NoncompactSpace M]
    (data : SmoothInitialData M) (centers : I → M) (region : I → Set SpatialPoint)
    (hcompact : ∀ patch, IsCompact (region patch))
    (hconvex : ∀ patch, Convex ℝ (region patch))
    (hunique : ∀ patch, UniqueDiffOn ℝ (region patch))
    (htarget : ∀ patch, region patch ⊆ (extChartAt (𝓡∂ 3) (centers patch)).target)
    (hcover : ∀ point, ∃ patch,
      point ∈ (extChartAt (𝓡∂ 3) (centers patch)).source ∧
      region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) (centers patch) point))
    (sequence : ℕ → M → ℝ)
    (hsmooth : ∀ index, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index))
    (bound holder exponent : I → ℝ) (hexponent : ∀ patch, 0 < exponent patch)
    (hbound : ∀ index patch point, point ∈ region patch →
      ‖scalarJetWithin (region patch)
        (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) point‖ ≤ bound patch)
    (hholder : ∀ index patch first, first ∈ region patch → ∀ second, second ∈ region patch →
      dist (fderivWithin ℝ (fderivWithin ℝ
          (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch)) (region patch) first)
        (fderivWithin ℝ (fderivWithin ℝ
          (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch)) (region patch) second) ≤
        holder patch * dist first second ^ exponent patch)
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop (𝓝 0))
    (coefficient regularizer forcing : M → ℝ) (hcoefficient : Continuous coefficient)
    (hequation : ∀ point ∈ (𝓡∂ 3).interior M, ∀ᶠ index in atTop,
      -data.laplacian (sequence index) point = coefficient point *
        data.regularizedGradientNorm (sequence index) (fun other => scale index * regularizer other) point +
          scale index * forcing point)
    (hneumann : ∀ point : BoundaryPoint M, ∀ᶠ index in atTop,
      mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = -scale index)
    (tailBound : M → ℝ) (htail : ∀ index point, |sequence index point| ≤ tailBound point)
    (htailDecay : Tendsto tailBound (cocompact M) (𝓝 0))
    (normalizationRegion : Set M) (hnormalizationCompact : IsCompact normalizationRegion)
    (hnormalized : ∀ index, ∃ point ∈ normalizationRegion, |sequence index point| = 1) : False := by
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
  obtain ⟨subsequence, hsubsequence, limit, hregular, hlocal, hfirst, hsecond⟩ :=
    exists_intrinsic_C2_convergent_subsequence_of_holder data centers region hcompact hconvex hunique
      htarget hcover sequence hsmooth bound holder exponent hexponent hbound hholder
  have hpointwise (point : M) :
      Tendsto (fun index => sequence (subsequence index) point) atTop (𝓝 (limit point)) :=
    hlocal.tendstoLocallyUniformlyOn.tendsto_at (mem_univ point)
  have hlimitDecay := pointwise_limit_tends_zero_of_common_bound hpointwise
    (fun point => Eventually.of_forall (fun index => htail (subsequence index) point)) htailDecay
  have huniform : TendstoUniformlyOn (sequence ∘ subsequence) limit atTop normalizationRegion :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hnormalizationCompact).mp
      hlocal.tendstoLocallyUniformlyOn
  obtain ⟨point, _, hvalue⟩ := uniform_limit_attains_normalization hnormalizationCompact
    hregular.continuous.continuousOn huniform (fun index => hnormalized (subsequence index))
  have hzero := data.zero_of_normalized_regularized_limit (sequence ∘ subsequence) limit hregular
    (scale ∘ subsequence) (hscale.comp hsubsequence.tendsto_atTop)
    coefficient regularizer forcing hcoefficient hfirst hsecond
    (fun point hpoint => hsubsequence.tendsto_atTop.eventually (hequation point hpoint))
    (fun point => hsubsequence.tendsto_atTop.eventually (hneumann point)) hlimitDecay point
  rw [hzero, abs_zero] at hvalue
  exact zero_ne_one hvalue

end

end JSPPenrose
