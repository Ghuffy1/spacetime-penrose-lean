module

public import JSPPenrose.EventualScalarCompactness
public import JSPPenrose.LocalHessianDerivativeLimit
public import JSPPenrose.ScalarLimitExtraction

/-!
Coordinate estimates on expanding domains give a global C2 scalar limit
when each fixed compact coordinate region eventually has C2 regularity,
a uniform two-jet bound and a common Holder modulus. No regularity is
required of the totalized sequence outside those eventual domains.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_C2_manifold_limit_of_eventual_coordinate_bounds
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
      ContDiffOn ℝ 2 (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) ∧
      (∀ point ∈ region patch, ‖scalarJetWithin (region patch)
        (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) point‖ ≤ bound patch) ∧
      ∀ first ∈ region patch, ∀ second ∈ region patch,
        dist (fderivWithin ℝ (fderivWithin ℝ
            (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
            (region patch) first)
          (fderivWithin ℝ (fderivWithin ℝ
            (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
            (region patch) second) ≤
          holder patch * dist first second ^ exponent patch) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 limit ∧
      (∀ point, Tendsto (fun index => sequence (subsequence index) point) atTop (𝓝 (limit point))) ∧
      ∀ patch,
        TendstoUniformlyOn
          (fun index => sequence (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
          (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) atTop (region patch) ∧
        TendstoUniformlyOn
          (fun index => fderivWithin ℝ
            (sequence (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
          (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
          atTop (region patch) ∧
        TendstoUniformlyOn
          (fun index => fderivWithin ℝ (fderivWithin ℝ
            (sequence (subsequence index) ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
            (region patch)) (region patch))
          (fderivWithin ℝ (fderivWithin ℝ
            (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch)) (region patch))
          atTop (region patch) := by
  obtain ⟨subsequence, hsubsequence, coordinates, hcoordinates⟩ :=
    exists_C2_convergent_coordinate_subsequence_of_eventual_holder region hcompact hconvex hunique
      (fun index patch => sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
      bound holder exponent hexponent heventual
  let limit : M → ℝ := fun point => limUnder atTop (fun index => sequence (subsequence index) point)
  have hequal (patch : I) : EqOn
      (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (coordinates patch) (region patch) := by
    intro point hpoint
    exact ((hcoordinates patch).2.1.tendsto_at hpoint).limUnder_eq
  have hregular (patch : I) : ContDiffOn ℝ 2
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
    exact scalar_contMDiffAt_of_coordinate_region limit (centers patch) point hsource
      (region patch) hneighborhood (hregular patch)
  · intro patch
    have hfirstEqual : EqOn
        (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
        (fderivWithin ℝ (coordinates patch) (region patch)) (region patch) :=
      fun point hpoint => fderivWithin_congr' (hequal patch) hpoint
    have hsecondEqual : EqOn
        (fderivWithin ℝ (fderivWithin ℝ
          (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch)) (region patch))
        (fderivWithin ℝ (fderivWithin ℝ (coordinates patch) (region patch)) (region patch))
        (region patch) := fun point hpoint => fderivWithin_congr' hfirstEqual hpoint
    exact ⟨(hcoordinates patch).2.1.congr_right (hequal patch).symm,
      (hcoordinates patch).2.2.1.congr_right hfirstEqual.symm,
      (hcoordinates patch).2.2.2.congr_right hsecondEqual.symm⟩

theorem intrinsicDifferential_tendsto_of_eventual_coordinate_derivative
    (data : SmoothInitialData M) (center : M) (sequence : ℕ → M → ℝ) (limit : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ (extChartAt (𝓡∂ 3) center).target)
    (hsequence : ∀ᶠ index in atTop, MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (sequence index)
      ((extChartAt (𝓡∂ 3) center).symm point))
    (hlimit : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) limit ((extChartAt (𝓡∂ 3) center).symm point))
    {region : Set SpatialPoint} (hregion : region ⊆ range (𝓡∂ 3))
    (hunique : UniqueDiffWithinAt ℝ region point)
    (hderivative : Tendsto (fun index =>
        fderivWithin ℝ (sequence index ∘ (extChartAt (𝓡∂ 3) center).symm) region point) atTop
      (𝓝 (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) center).symm) region point))) :
    Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index)
        ((extChartAt (𝓡∂ 3) center).symm point)) atTop
      (𝓝 (mvfderiv (I := 𝓡∂ 3) limit ((extChartAt (𝓡∂ 3) center).symm point))) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let chartDerivative := mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) (extChartAt (𝓡∂ 3) center)
    ((extChartAt (𝓡∂ 3) center).symm point)
  have hcontinuous : Continuous (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative.comp chartDerivative) :=
    continuous_id.clm_comp continuous_const
  rw [intrinsicDifferential_eq_coordinate_derivative center limit hpoint hlimit hregion hunique]
  apply (hcontinuous.continuousAt.tendsto.comp hderivative).congr'
  filter_upwards [hsequence] with index hregular
  exact (intrinsicDifferential_eq_coordinate_derivative center (sequence index) hpoint
    hregular hregion hunique).symm

theorem exists_intrinsic_C2_convergent_subsequence_of_eventual_holder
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
      ContDiffOn ℝ 2 (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch) ∧
      (∀ point ∈ region patch, ‖scalarJetWithin (region patch)
        (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) point‖ ≤ bound patch) ∧
      ∀ first ∈ region patch, ∀ second ∈ region patch,
        dist (fderivWithin ℝ (fderivWithin ℝ
            (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
            (region patch) first)
          (fderivWithin ℝ (fderivWithin ℝ
            (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
            (region patch) second) ≤
          holder patch * dist first second ^ exponent patch) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 limit ∧
      TendstoLocallyUniformly (sequence ∘ subsequence) limit atTop ∧
      (∀ point, Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence (subsequence index)) point)
        atTop (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point))) ∧
      (∀ point ∈ (𝓡∂ 3).interior M,
        Tendsto (fun index => data.hessianTensor (sequence (subsequence index)) point)
          atTop (𝓝 (data.hessianTensor limit point))) := by
  obtain ⟨subsequence, hsubsequence, limit, hregular, hpointwise, hcoordinates⟩ :=
    exists_C2_manifold_limit_of_eventual_coordinate_bounds centers region hcompact hconvex hunique
      hcover sequence bound holder exponent hexponent heventual
  have hlocalRegular (point : M) : ∀ᶠ index in atTop,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence (subsequence index)) point := by
    obtain ⟨patch, hsource, hneighborhood⟩ := hcover point
    filter_upwards [hsubsequence.tendsto_atTop.eventually (heventual patch)] with index hindex
    exact scalar_contMDiffAt_of_coordinate_region (sequence (subsequence index))
      (centers patch) point hsource (region patch) hneighborhood hindex.1
  refine ⟨subsequence, hsubsequence, limit, hregular,
    locally_uniform_of_coordinate_limits centers region hcover (sequence ∘ subsequence) limit
      (fun patch => (hcoordinates patch).1), ?_, ?_⟩
  · intro point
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
    have h := (interiorSmoothCoordinateChart (centers patch)).hessian_tendsto_of_eventually_contMDiffAt_two
      data (sequence ∘ subsequence) limit
      (show coordinate ∈ (interiorSmoothCoordinateChart (centers patch)).chart.target by
        simpa only [interiorSmoothCoordinateChart, interiorEuclideanChart_target] using hchartInterior)
      (hlocalRegular ((extChartAt (𝓡∂ 3) (centers patch)).symm coordinate)) hregular.contMDiffAt
      hfirst hsecond
    change Tendsto (fun index => data.hessianTensor (sequence (subsequence index))
      ((extChartAt (𝓡∂ 3) (centers patch)).symm
        (extChartAt (𝓡∂ 3) (centers patch) point))) atTop
      (𝓝 (data.hessianTensor limit ((extChartAt (𝓡∂ 3) (centers patch)).symm
        (extChartAt (𝓡∂ 3) (centers patch) point)))) at h
    convert h using 1 <;> rw [(extChartAt (𝓡∂ 3) (centers patch)).left_inv hsource]

end

end JSPPenrose
