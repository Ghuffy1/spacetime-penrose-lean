module

public import JSPPenrose.SurfaceConnection
public import JSPPenrose.SurfaceDefiningFunction

/-!
An immersion chart gives a smooth local retraction to the surface. Every
smooth vector field along the embedding consequently has a smooth ambient
extension near the chosen surface point.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

variable {surface : EmbeddedSurface M S} {point : S}

def immersionRetraction
    (immersion : IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point)
    (ambient : M) : S :=
  (immersion.domChart.extend (𝓡 2)).symm
    ((immersion.equiv.symm (immersion.codChart.extend (𝓡∂ 3) ambient)).1)

theorem immersionRetraction_apply
    (immersion : IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point)
    {other : S} (hother : other ∈ immersion.domChart.source) :
    immersionRetraction immersion (surface.map other) = other := by
  have htarget : immersion.domChart.extend (𝓡 2) other ∈
      (immersion.domChart.extend (𝓡 2)).target :=
    (immersion.domChart.extend (𝓡 2)).map_source
      (by simpa only [OpenPartialHomeomorph.extend_source] using hother)
  have hcoordinates := immersion.writtenInCharts htarget
  simp only [Function.comp_apply] at hcoordinates
  rw [immersion.domChart.extend_left_inv hother] at hcoordinates
  unfold immersionRetraction
  rw [hcoordinates, ContinuousLinearEquiv.symm_apply_apply,
    immersion.domChart.extend_left_inv hother]

theorem immersionRetraction_smoothAt
    (immersion : IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point) :
    ContMDiffAt (𝓡∂ 3) (𝓡 2) ∞
      (immersionRetraction immersion) (surface.map point) := by
  let projection : SpatialPoint →L[ℝ] SurfacePoint :=
    (ContinuousLinearMap.fst ℝ SurfacePoint ℝ).comp immersion.equiv.symm.toContinuousLinearMap
  have hprojection : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SurfacePoint) ∞
      (fun ambient => projection (immersion.codChart.extend (𝓡∂ 3) ambient))
      (surface.map point) :=
    projection.contDiff.contMDiff.contMDiffAt.comp (surface.map point)
      (immersion.codChart.contMDiffAt_extend immersion.codChart_mem_maximalAtlas
        immersion.mem_codChart_source)
  have htarget : immersion.domChart.extend (𝓡 2) point ∈
      (immersion.domChart.extend (𝓡 2)).target :=
    (immersion.domChart.extend (𝓡 2)).map_source
      (by simpa only [OpenPartialHomeomorph.extend_source] using immersion.mem_domChart_source)
  have hcoordinates := immersion.writtenInCharts htarget
  simp only [Function.comp_apply] at hcoordinates
  rw [immersion.domChart.extend_left_inv immersion.mem_domChart_source] at hcoordinates
  have hprojected : projection (immersion.codChart.extend (𝓡∂ 3) (surface.map point)) =
      immersion.domChart.extend (𝓡 2) point := by
    rw [hcoordinates]
    simp only [projection, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hinverse : ContMDiffAt 𝓘(ℝ, SurfacePoint) (𝓡 2) ∞
      (immersion.domChart.extend (𝓡 2)).symm
      (projection (immersion.codChart.extend (𝓡∂ 3) (surface.map point))) := by
    rw [hprojected]
    simpa only [OpenPartialHomeomorph.extend_coe_symm,
      OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_def, id_eq] using
      (contMDiffAt_symm_of_mem_maximalAtlas immersion.domChart_mem_maximalAtlas
        (immersion.domChart.map_source immersion.mem_domChart_source))
  exact hinverse.comp (surface.map point) hprojection

theorem exists_smooth_ambient_extension (surface : EmbeddedSurface M S)
    (point : S) (field : ∀ other : S, SpatialTangent (surface.map other))
    (hfield : ContMDiffAt (𝓡 2) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint (surface.map other) (field other)) point) :
    ∃ extension : SpatialVectorField M,
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun ambient => TotalSpace.mk' SpatialPoint ambient (extension ambient))
        (surface.map point) ∧
      ∀ᶠ other in 𝓝 point, extension (surface.map other) = field other := by
  let immersion := surface.realComplement_immersionAt point
  let retract := immersionRetraction immersion
  have hretract := immersionRetraction_smoothAt immersion
  have hretractPoint : retract (surface.map point) = point :=
    immersionRetraction_apply immersion immersion.mem_domChart_source
  let trivialization :=
    trivializationAt SpatialPoint (SpatialTangent : M → Type _) (surface.map point)
  have hbase : surface.map point ∈ trivialization.baseSet :=
    mem_baseSet_trivializationAt SpatialPoint _ (surface.map point)
  let coefficients : S → SpatialPoint := fun other =>
    (trivialization (TotalSpace.mk' SpatialPoint (surface.map other) (field other))).2
  have hcoefficients : ContMDiffAt (𝓡 2) 𝓘(ℝ, SpatialPoint) ∞ coefficients point :=
    ((trivialization.contMDiffAt_iff (trivialization.mem_source.mpr hbase)).mp hfield).2
  let extension : SpatialVectorField M := fun ambient =>
    trivialization.symmL ℝ ambient (coefficients (retract ambient))
  refine ⟨extension, ?_, ?_⟩
  · apply (trivialization.contMDiffAt_section_iff hbase).mpr
    have hcomposed : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞
        (coefficients ∘ retract) (surface.map point) := by
      apply ContMDiffAt.comp (surface.map point) _ hretract
      change ContMDiffAt (𝓡 2) 𝓘(ℝ, SpatialPoint) ∞ coefficients
        (retract (surface.map point))
      rwa [hretractPoint]
    apply hcomposed.congr_of_eventuallyEq
    filter_upwards [trivialization.open_baseSet.mem_nhds hbase] with ambient hambient
    change (trivialization (TotalSpace.mk' SpatialPoint ambient
      (trivialization.symmL ℝ ambient (coefficients (retract ambient))))).2 =
        coefficients (retract ambient)
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ trivialization hambient]
    exact trivialization.continuousLinearMapAt_symmL hambient _
  · have himage : ∀ᶠ other in 𝓝 point, surface.map other ∈ trivialization.baseSet :=
      surface.smoothEmbedding.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (trivialization.open_baseSet.mem_nhds hbase)
    filter_upwards [immersion.domChart.open_source.mem_nhds immersion.mem_domChart_source,
      himage] with other hother himageOther
    change trivialization.symmL ℝ (surface.map other)
      (coefficients (immersionRetraction immersion (surface.map other))) = field other
    rw [immersionRetraction_apply immersion hother]
    change trivialization.symmL ℝ (surface.map other)
      ((trivialization (TotalSpace.mk' SpatialPoint (surface.map other) (field other))).2) = _
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ trivialization himageOther]
    exact trivialization.symmL_continuousLinearMapAt himageOther _

theorem exists_smooth_tangent_extension (surface : EmbeddedSurface M S)
    (point : S) (field : SurfaceVectorField S)
    (hfield : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (field other)) point) :
    ∃ extension : SpatialVectorField M,
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun ambient => TotalSpace.mk' SpatialPoint ambient (extension ambient))
        (surface.map point) ∧
      ∀ᶠ other in 𝓝 point,
        extension (surface.map other) = surface.differential other (field other) :=
  surface.exists_smooth_ambient_extension point
    (fun other => surface.differential other (field other))
    (surface.contMDiffAt_differential_apply hfield)

end

end JSPPenrose.EmbeddedSurface
