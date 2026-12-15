module

public import JSPPenrose.CountableScalarCompactness
public import JSPPenrose.ScalarJetEstimates
public import JSPPenrose.CoordinateDerivativeLimit

/-!
Countable local coordinate limits of the same scalar sequence agree on
overlaps. They define a global C2 function, including at the original
boundary, when the compact coordinate regions cover relative neighborhoods.
The uniform coordinate estimates are explicit hypotheses.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem scalar_contMDiffAt_of_coordinate_region
    (function : M → ℝ) (center point : M)
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center).source)
    (region : Set SpatialPoint)
    (hneighborhood : region ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) center point))
    (hsmooth : ContDiffOn ℝ 2 (function ∘ (extChartAt (𝓡∂ 3) center).symm) region) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point := by
  have hcoordinate : extChartAt (𝓡∂ 3) center point ∈ region :=
    mem_of_mem_nhdsWithin
      (extChartAt_target_subset_range center ((extChartAt (𝓡∂ 3) center).map_source hpoint))
      hneighborhood
  have hregular := (hsmooth _ hcoordinate).mono_of_mem_nhdsWithin hneighborhood
  apply (contMDiffAt_iff_source_of_mem_source
    (I := 𝓡∂ 3) (I' := 𝓘(ℝ, ℝ)) (by simpa only [extChartAt_source] using hpoint)).mpr
  exact hregular.contMDiffWithinAt

theorem exists_C2_manifold_limit_of_coordinate_bounds
    {I : Type*} [Countable I] (centers : I → M)
    (region : I → Set SpatialPoint)
    (hcompact : ∀ patch, IsCompact (region patch))
    (hconvex : ∀ patch, Convex ℝ (region patch))
    (hunique : ∀ patch, UniqueDiffOn ℝ (region patch))
    (hcover : ∀ point, ∃ patch,
      point ∈ (extChartAt (𝓡∂ 3) (centers patch)).source ∧
      region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) (centers patch) point))
    (sequence : ℕ → M → ℝ)
    (hsmooth : ∀ index patch, ContDiffOn ℝ 2
      (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (region patch))
    (hequicontinuous : ∀ patch, Equicontinuous
      (fun index (point : region patch) => scalarJetWithin (region patch)
        (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) point))
    (bound : I → ℝ) (hbound : ∀ index patch point, point ∈ region patch →
      ‖scalarJetWithin (region patch)
        (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) point‖ ≤ bound patch) :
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
    exists_C2_convergent_coordinate_subsequence region hcompact hconvex hunique
      (fun index patch => sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
      hsmooth hequicontinuous bound hbound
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

theorem intrinsicDifferential_eq_coordinate_derivative
    (center : M) (function : M → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center).target)
    (hdifferentiable : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function
      ((extChartAt (𝓡∂ 3) center).symm point))
    {region : Set SpatialPoint} (hregion : region ⊆ range (𝓡∂ 3))
    (hunique : UniqueDiffWithinAt ℝ region point) :
    mvfderiv (I := 𝓡∂ 3) function ((extChartAt (𝓡∂ 3) center).symm point) =
      (fderivWithin ℝ (function ∘ (extChartAt (𝓡∂ 3) center).symm) region point).comp
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) (extChartAt (𝓡∂ 3) center)
          ((extChartAt (𝓡∂ 3) center).symm point)) := by
  have hinverse := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ 3) hpoint
  have hcomposition := mvfderiv_comp_mfderivWithin point hdifferentiable hinverse
    ((𝓡∂ 3).uniqueMDiffOn point (extChartAt_target_subset_range center hpoint))
  have hcoordinateDerivative :
      fderivWithin ℝ (function ∘ (extChartAt (𝓡∂ 3) center).symm) (range (𝓡∂ 3)) point =
        (mvfderiv (I := 𝓡∂ 3) function ((extChartAt (𝓡∂ 3) center).symm point)).comp
          (mfderivWithin 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) (extChartAt (𝓡∂ 3) center).symm
            (range (𝓡∂ 3)) point) := by
    rw [mvfderivWithin_eq_fderivWithin] at hcomposition
    exact hcomposition
  have hcoordinate := (hdifferentiable.comp_mdifferentiableWithinAt point hinverse).differentiableWithinAt
  have hfirst := hcoordinate.hasFDerivWithinAt
  rw [hcoordinateDerivative] at hfirst
  rw [(hfirst.mono hregion).fderivWithin hunique]
  ext vector
  simp only [ContinuousLinearMap.comp_apply]
  exact (congrArg
    (fun derivative => mvfderiv (I := 𝓡∂ 3) function
      ((extChartAt (𝓡∂ 3) center).symm point) (derivative vector))
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hpoint)).symm

theorem intrinsicDifferential_tendsto_of_coordinate_derivative
    (data : SmoothInitialData M) (center : M) (sequence : ℕ → M → ℝ) (limit : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ (extChartAt (𝓡∂ 3) center).target)
    (hsequence : ∀ index, MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (sequence index)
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
  have h := hcontinuous.continuousAt.tendsto.comp hderivative
  have hsequenceEq : (fun index => mvfderiv (I := 𝓡∂ 3) (sequence index)
      ((extChartAt (𝓡∂ 3) center).symm point)) =
      (fun index => (fderivWithin ℝ (sequence index ∘ (extChartAt (𝓡∂ 3) center).symm)
        region point).comp chartDerivative) := by
    funext index
    exact intrinsicDifferential_eq_coordinate_derivative center (sequence index) hpoint
      (hsequence index) hregion hunique
  rw [hsequenceEq, intrinsicDifferential_eq_coordinate_derivative center limit hpoint hlimit hregion hunique]
  exact h

end

end JSPPenrose
