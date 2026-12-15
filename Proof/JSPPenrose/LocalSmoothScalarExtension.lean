module

public import JSPPenrose.SurfaceAmbientExtension
public import Mathlib.Geometry.Manifold.BumpFunction

/-!
A smooth scalar on an embedded surface has a globally smooth ambient
extension agreeing near a chosen point. The proof uses an actual local
retraction and a bump supported in its smooth domain.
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

theorem exists_global_smooth_local_scalar_extension (surface : EmbeddedSurface M S)
    (function : S → ℝ) (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    (point : S) :
    ∃ extension : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ extension ∧
      HasCompactSupport extension ∧
      ∀ᶠ other in 𝓝 point, extension (surface.map other) = function other := by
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
  obtain ⟨bump, _htrue, hbump⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 3) (surface.map point)).mem_iff.mp
      (hallowedOpen.mem_nhds hallowedPoint)
  let extension : M → ℝ := fun ambient => bump ambient * function (retraction ambient)
  have hextension : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ extension := by
    apply contMDiff_of_tsupport
    intro ambient hambient
    have hinAllowed : ambient ∈ allowed := hbump (tsupport_mul_subset_left hambient)
    exact bump.contMDiffAt.mul ((hfunction (retraction ambient)).comp ambient (hretractionSmooth hinAllowed))
  refine ⟨extension, hextension, bump.hasCompactSupport.mul_right, ?_⟩
  have hbumpOne := (surface.smoothEmbedding.contMDiff.continuous.continuousAt).eventually bump.eventuallyEq_one
  filter_upwards [immersion.domChart.open_source.mem_nhds immersion.mem_domChart_source,
    hbumpOne] with other hother hone
  change bump (surface.map other) * function (immersionRetraction immersion (surface.map other)) = function other
  rw [hone, immersionRetraction_apply immersion hother]
  simp only [Pi.one_apply, one_mul]

end

end JSPPenrose.EmbeddedSurface
