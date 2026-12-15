module

public import JSPPenrose.InteriorImmersionModel

/-!
An embedded smooth surface with injective differential has the chart-normal
form used by the enclosure arguments wherever its image lies in the interior.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem isImmersionAtOfComplement_of_interior (map : S → M)
    (hsmooth : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ map) (hembedding : IsEmbedding map)
    (hinjective : ∀ point, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) map point))
    (point : S) (hinterior : (𝓡∂ 3).IsInteriorPoint (map point)) :
    IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ map point := by
  obtain ⟨coordinates, hbase, hforward, hinverse, -, hparametrization⟩ :=
    exists_surface_straightening map hsmooth hembedding hinjective point hinterior
  let shift := 1 - (coordinates (map point)).1 0
  let model := InteriorImmersionModel.chart shift
  let target := coordinates.trans model
  have hmodelBase : coordinates (map point) ∈ model.source := by
    apply InteriorImmersionModel.chart_mem_source
    dsimp only [shift]
    linarith
  have htargetBase : map point ∈ target.source := ⟨hbase, hmodelBase⟩
  have htargetSmooth : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ target target.source :=
    (InteriorImmersionModel.chart_smooth shift).comp
      (hforward.mono inter_subset_left) inter_subset_right
  have htargetInverse : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ target.symm target.target :=
    hinverse.comp ((InteriorImmersionModel.chart_symm_smooth shift).mono inter_subset_left)
      inter_subset_right
  let originalSource := chartAt SurfacePoint point
  let translation := (Homeomorph.addRight (InteriorImmersionModel.shiftVector shift)).toOpenPartialHomeomorph
  let translatedSource := originalSource.trans translation
  have htranslation : ContMDiff (𝓡 2) (𝓡 2) ∞ translation := by
    apply ContDiff.contMDiff
    change ContDiff ℝ ∞ (fun coordinate : SurfacePoint =>
      coordinate + InteriorImmersionModel.shiftVector shift)
    fun_prop
  have htranslationInverse : ContMDiff (𝓡 2) (𝓡 2) ∞ translation.symm := by
    apply ContDiff.contMDiff
    change ContDiff ℝ ∞ (fun coordinate : SurfacePoint =>
      coordinate - InteriorImmersionModel.shiftVector shift)
    fun_prop
  have htranslatedBase : point ∈ translatedSource.source :=
    ⟨mem_chart_source SurfacePoint point, mem_univ _⟩
  have htranslatedSmooth : ContMDiffOn (𝓡 2) (𝓡 2) ∞ translatedSource translatedSource.source :=
    htranslation.comp_contMDiffOn
      ((contMDiffOn_chart (I := 𝓡 2) (n := ∞)).mono inter_subset_left)
  have htranslatedInverse : ContMDiffOn (𝓡 2) (𝓡 2) ∞
      translatedSource.symm translatedSource.target :=
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞)).comp htranslationInverse.contMDiffOn
      inter_subset_right
  have hmapNeighborhood : ∀ᶠ other in 𝓝 point, map other ∈ target.source :=
    hsmooth.continuous.continuousAt.preimage_mem_nhds (target.open_source.mem_nhds htargetBase)
  obtain ⟨neighborhood, hneighborhood, hopen, hpoint⟩ :=
    mem_nhds_iff.mp (hparametrization.and hmapNeighborhood)
  let source := translatedSource.restrOpen neighborhood hopen
  apply IsImmersionAtOfComplement.mk_of_charts InteriorImmersionModel.split source target
    ⟨htranslatedBase, hpoint⟩ htargetBase
    (source.mem_maximalAtlas_of_contMDiffOn
      (htranslatedSmooth.mono inter_subset_left) (htranslatedInverse.mono inter_subset_left))
    (target.mem_maximalAtlas_of_contMDiffOn htargetSmooth htargetInverse)
    (fun other hother => (hneighborhood hother.2).2)
  intro coordinate hcoordinate
  let original := (source.extend (𝓡 2)).symm coordinate
  have horiginal : original ∈ source.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using
      (source.extend (𝓡 2)).map_target hcoordinate
  have hparam := (hneighborhood horiginal.2).1
  have htarget := (hneighborhood horiginal.2).2
  have hmodelSource : coordinates (map original) ∈ (InteriorImmersionModel.chart shift).source := by
    simpa only [Set.mem_preimage, model, OpenPartialHomeomorph.symm_symm] using htarget.2
  change ((InteriorImmersionModel.chart shift).extend (𝓡∂ 3)) (coordinates (map original)) =
    InteriorImmersionModel.split (coordinate, 0)
  rw [InteriorImmersionModel.chart_extend shift hmodelSource, hparam]
  have hsourceValue : (source.extend (𝓡 2)) original =
      (chartAt SurfacePoint point) original + InteriorImmersionModel.shiftVector shift := rfl
  have hround : (source.extend (𝓡 2)) original = coordinate :=
    (source.extend (𝓡 2)).right_inv hcoordinate
  rw [hsourceValue] at hround
  simpa only [Prod.mk_add_mk, add_zero] using
    congrArg (fun value : SurfacePoint => InteriorImmersionModel.split (value, 0)) hround

theorem isSmoothEmbedding_of_interior (map : S → M)
    (hsmooth : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ map) (hembedding : IsEmbedding map)
    (hinjective : ∀ point, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) map point))
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (map point)) :
    IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ map := by
  have himmersion : IsImmersionOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ map :=
    fun point => isImmersionAtOfComplement_of_interior map hsmooth hembedding hinjective
      point (hinterior point)
  exact ⟨himmersion.isImmersion, hembedding⟩

end

end JSPPenrose
