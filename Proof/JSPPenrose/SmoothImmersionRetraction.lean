module

public import JSPPenrose.LocalSmoothScalarExtension

/-!
An embedded surface admits a smooth retraction on an actual open ambient
neighborhood of each surface point. This supplies an open smooth domain
for extending globally smooth fields along the embedding.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem exists_smooth_local_retraction (surface : EmbeddedSurface M S) (point : S) :
    ∃ (domain : Set M) (retraction : M → S), IsOpen domain ∧ surface.map point ∈ domain ∧
      ContMDiffOn (𝓡∂ 3) (𝓡 2) ∞ retraction domain ∧
      ∀ᶠ other in 𝓝 point, retraction (surface.map other) = other := by
  let immersion := surface.realComplement_immersionAt point
  let projection : SpatialPoint →L[ℝ] SurfacePoint :=
    (ContinuousLinearMap.fst ℝ SurfacePoint ℝ).comp immersion.equiv.symm.toContinuousLinearMap
  let coordinate : M → SurfacePoint := fun ambient =>
    projection (immersion.codChart.extend (𝓡∂ 3) ambient)
  let target := (immersion.domChart.extend (𝓡 2)).target
  let allowed := immersion.codChart.source ∩ coordinate ⁻¹' target
  have htargetOpen : IsOpen target := by
    simpa only [target, OpenPartialHomeomorph.extend_target', modelWithCornersSelf_coe,
      Set.image_id] using immersion.domChart.open_target
  have hcoordinateSmooth {ambient : M} (hambient : ambient ∈ immersion.codChart.source) :
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SurfacePoint) ∞ coordinate ambient :=
    projection.contDiff.contMDiff.contMDiffAt.comp ambient
      (immersion.codChart.contMDiffAt_extend immersion.codChart_mem_maximalAtlas hambient)
  have hcoordinateContinuous : ContinuousOn coordinate immersion.codChart.source :=
    fun ambient hambient => (hcoordinateSmooth hambient).continuousAt.continuousWithinAt
  have hallowedOpen : IsOpen allowed :=
    hcoordinateContinuous.isOpen_inter_preimage immersion.codChart.open_source htargetOpen
  have hprojected : coordinate (surface.map point) = immersion.domChart.extend (𝓡 2) point := by
    have htarget := (immersion.domChart.extend (𝓡 2)).map_source
      (by simpa only [OpenPartialHomeomorph.extend_source] using immersion.mem_domChart_source)
    have h := immersion.writtenInCharts htarget
    simp only [Function.comp_apply] at h
    rw [immersion.domChart.extend_left_inv immersion.mem_domChart_source] at h
    simp only [coordinate, projection, ContinuousLinearMap.comp_apply]
    rw [h]
    change (immersion.equiv.symm
      (immersion.equiv (immersion.domChart.extend (𝓡 2) point, (0 : ℝ)))).1 = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hallowedPoint : surface.map point ∈ allowed := by
    refine ⟨immersion.mem_codChart_source, ?_⟩
    change coordinate (surface.map point) ∈ target
    rw [hprojected]
    exact (immersion.domChart.extend (𝓡 2)).map_source
      (by simpa only [OpenPartialHomeomorph.extend_source] using immersion.mem_domChart_source)
  let retraction := immersionRetraction immersion
  have hretractionSmooth {ambient : M} (hambient : ambient ∈ allowed) :
      ContMDiffAt (𝓡∂ 3) (𝓡 2) ∞ retraction ambient := by
    have hinverse : ContMDiffAt 𝓘(ℝ, SurfacePoint) (𝓡 2) ∞
        (immersion.domChart.extend (𝓡 2)).symm (coordinate ambient) := by
      have htarget : coordinate ambient ∈ (immersion.domChart.extend (𝓡 2)).target := hambient.2
      simpa only [OpenPartialHomeomorph.extend_coe_symm,
        OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_def, id_eq] using
        (contMDiffAt_symm_of_mem_maximalAtlas immersion.domChart_mem_maximalAtlas
          (show coordinate ambient ∈ immersion.domChart.target by
            simpa only [OpenPartialHomeomorph.extend_target', modelWithCornersSelf_coe,
              Set.image_id] using htarget))
    exact hinverse.comp ambient (hcoordinateSmooth hambient.1)
  refine ⟨allowed, retraction, hallowedOpen, hallowedPoint,
    (fun ambient hambient => (hretractionSmooth hambient).contMDiffWithinAt), ?_⟩
  filter_upwards [immersion.domChart.open_source.mem_nhds immersion.mem_domChart_source]
    with other hother
  exact immersionRetraction_apply immersion hother

end

end JSPPenrose.EmbeddedSurface
