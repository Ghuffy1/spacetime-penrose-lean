import JSPPenrose.NormalCollarCompactData
import JSPPenrose.SupportedMetricTransplantCutoff

/-!
The inverse normal collar is a smooth immersion into the compact product
on the open strip between its endpoints. This gives an actual ambient
transplant of any smooth data on that compact product.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 100000

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [hinterval : Fact (left < right)]

attribute [local instance] ProductCollar.compactRechartProductChartedSpace ProductCollar.compactRechartProductIsManifold

def inverseStrip (collar : OpenPartialHomeomorph (ℝ × S) M) : Set M :=
  collar.target ∩ (fun point => (collar.symm point).1) ⁻¹' Ioo left right

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] hinterval in
theorem inverseStrip_isOpen (collar : OpenPartialHomeomorph (ℝ × S) M) :
    IsOpen (inverseStrip (left := left) (right := right) collar) := by
  exact (continuous_fst.comp_continuousOn collar.continuousOn_symm).isOpen_inter_preimage
    collar.open_target isOpen_Ioo

def compactInverse (collar : OpenPartialHomeomorph (ℝ × S) M) (point : M) :
    S × Icc left right :=
  ((collar.symm point).2, projIcc left right hinterval.out.le (collar.symm point).1)

omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡 2) ∞ S] in
theorem compactInverse_smoothOn (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ (compactInverse (left := left) (right := right) collar)
      (inverseStrip (left := left) (right := right) collar) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
    ProductCollar.compactHalfSpaceAtlas
  have htime := (contMDiff_fst.comp_contMDiffOn hbackward).mono (inter_subset_left : inverseStrip (left := left) (right := right) collar ⊆ collar.target)
  have hsurface := (contMDiff_snd.comp_contMDiffOn hbackward).mono (inter_subset_left : inverseStrip (left := left) (right := right) collar ⊆ collar.target)
  have hprojection : ContMDiffOn (𝓡∂ 3) (𝓡∂ 1) ∞
      (fun point => projIcc left right hinterval.out.le (collar.symm point).1) (inverseStrip (left := left) (right := right) collar) :=
    contMDiffOn_projIcc.comp htime (fun point hpoint => ⟨hpoint.2.1.le, hpoint.2.2.le⟩)
  exact ProductCollar.compactHalfSpaceDiffeomorph.contMDiff.comp_contMDiffOn
    (hsurface.prodMk hprojection)

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] in
theorem compactMap_compactInverse (collar : OpenPartialHomeomorph (ℝ × S) M)
    (point : M) (hpoint : point ∈ inverseStrip (left := left) (right := right) collar) :
    compactMap collar (compactInverse (left := left) (right := right) collar point) = point := by
  change collar (((projIcc left right hinterval.out.le (collar.symm point).1 : Icc left right) : ℝ),
    (collar.symm point).2) = point
  rw [projIcc_of_mem hinterval.out.le ⟨hpoint.2.1.le, hpoint.2.2.le⟩]
  exact collar.right_inv hpoint.1

theorem compactInverse_differential_injective (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (point : M) (hpoint : point ∈ inverseStrip (left := left) (right := right) collar) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactInverse (left := left) (right := right) collar) point) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
    ProductCollar.compactHalfSpaceAtlas
  have hmap := compactMap_smooth collar hforward hcontained
  have hinverse := (compactInverse_smoothOn (left := left) (right := right) collar hbackward point hpoint).contMDiffAt
    ((inverseStrip_isOpen (left := left) (right := right) collar).mem_nhds hpoint)
  have hagree : (compactMap collar ∘ compactInverse (left := left) (right := right) collar) =ᶠ[𝓝 point]
      (id : M → M) := by
    filter_upwards [(inverseStrip_isOpen (left := left) (right := right) collar).mem_nhds hpoint] with other hother
    exact compactMap_compactInverse (left := left) (right := right) collar other hother
  have hderivative : mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactMap collar ∘ compactInverse (left := left) (right := right) collar) point =
    mfderiv (𝓡∂ 3) (𝓡∂ 3) (id : M → M) point := hagree.mfderiv_eq
  rw [mfderiv_comp point (hmap.contMDiffAt.mdifferentiableAt (by simp))
    (hinverse.mdifferentiableAt (by simp)), mfderiv_id] at hderivative
  have hleftInverse : Function.LeftInverse
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactMap collar) (compactInverse (left := left) (right := right) collar point))
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) (compactInverse (left := left) (right := right) collar) point) := by
    intro vector
    exact congrArg (fun linear => linear vector) hderivative
  exact hleftInverse.injective

theorem exists_ambient_transplant [T2Space M] [SigmaCompactSpace M] [CompactSpace S]
    (original : SmoothInitialData M) (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (compact : Set M) (hcompact : IsCompact compact)
    (hsubset : compact ⊆ inverseStrip (left := left) (right := right) collar) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
      ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    ∀ incoming : SmoothInitialData (S × Icc left right),
      ∃ neighborhood : Set M, ∃ result : SmoothInitialData M,
        IsOpen neighborhood ∧ compact ⊆ neighborhood ∧
        neighborhood ⊆ inverseStrip (left := left) (right := right) collar ∧
        (∀ point ∈ neighborhood,
          result.metric.inner point = SmoothMetricPullback.form incoming.metric (compactInverse (left := left) (right := right) collar) point ∧
          result.secondFundamentalForm point =
            SmoothMetricPullback.tensor incoming.secondFundamentalForm (compactInverse (left := left) (right := right) collar) point) ∧
        ∀ point ∉ inverseStrip (left := left) (right := right) collar,
          result.metric.inner point = original.metric.inner point ∧
          result.secondFundamentalForm point = original.secondFundamentalForm point := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) :=
    ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  intro incoming
  obtain ⟨cutoff, neighborhood, result, _, _, hopen, hcontains, hinside, _, hagrees, houtside⟩ :=
    original.exists_supported_pullback_data incoming (compactInverse (left := left) (right := right) collar)
      (inverseStrip (left := left) (right := right) collar) compact (inverseStrip_isOpen (left := left) (right := right) collar) hcompact hsubset
      (compactInverse_smoothOn (left := left) (right := right) collar hbackward)
      (compactInverse_differential_injective collar hforward hbackward hcontained)
  exact ⟨neighborhood, result, hopen, hcontains, hinside, hagrees, houtside⟩

end

end JSPPenrose.NormalCollarData
