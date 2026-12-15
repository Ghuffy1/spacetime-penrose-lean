module

public import JSPPenrose.SmoothImmersionRetraction
public import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
A globally smooth vector field along an embedded surface has an ambient
extension smooth on an open neighborhood of each chosen point. The proof
retains a fixed bundle trivialization and a genuine smooth retraction
domain throughout.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem exists_smooth_open_ambient_extension (surface : EmbeddedSurface M S)
    (field : ∀ point : S, SpatialTangent (surface.map point))
    (hfield : ContMDiff (𝓡 2) (𝓡∂ 3).tangent ∞
      (fun point => TotalSpace.mk' SpatialPoint (surface.map point) (field point)))
    (point : S) :
    ∃ (domain : Set M) (extension : SpatialVectorField M),
      IsOpen domain ∧ surface.map point ∈ domain ∧
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun ambient => TotalSpace.mk' SpatialPoint ambient (extension ambient)) domain ∧
      ∀ᶠ other in 𝓝 point, extension (surface.map other) = field other := by
  obtain ⟨domain, retract, hopen, hbase, hretract, hretractEq⟩ :=
    surface.exists_smooth_local_retraction point
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) (surface.map point)
  have htrivialBase : surface.map point ∈ trivialization.baseSet :=
    mem_baseSet_trivializationAt SpatialPoint _ (surface.map point)
  let coefficients : S → SpatialPoint := fun other =>
    (trivialization (TotalSpace.mk' SpatialPoint (surface.map other) (field other))).2
  let allowed : Set M := domain ∩ trivialization.baseSet ∩
    (surface.map ∘ retract) ⁻¹' trivialization.baseSet
  have hallowedOpen : IsOpen allowed := by
    have hcomposition : ContinuousOn (surface.map ∘ retract) domain :=
      surface.smoothEmbedding.contMDiff.continuous.comp_continuousOn hretract.continuousOn
    have hpreimage := hcomposition.isOpen_inter_preimage hopen trivialization.open_baseSet
    simpa only [allowed, inter_assoc, inter_left_comm, inter_comm] using
      hpreimage.inter trivialization.open_baseSet
  have hretractBase : retract (surface.map point) = point := hretractEq.self_of_nhds
  have hallowedBase : surface.map point ∈ allowed := by
    refine ⟨⟨hbase, htrivialBase⟩, ?_⟩
    change surface.map (retract (surface.map point)) ∈ trivialization.baseSet
    rw [hretractBase]
    exact htrivialBase
  let extension : SpatialVectorField M := fun ambient =>
    trivialization.symmL ℝ ambient (coefficients (retract ambient))
  refine ⟨allowed, extension, hallowedOpen, hallowedBase, ?_, ?_⟩
  · intro ambient hambient
    have hretractAt := (hretract ambient hambient.1.1).contMDiffAt (hopen.mem_nhds hambient.1.1)
    have hfieldBase : TotalSpace.mk' SpatialPoint (surface.map (retract ambient))
        (field (retract ambient)) ∈ trivialization.source :=
      trivialization.mem_source.mpr hambient.2
    have hcoefficients : ContMDiffAt (𝓡 2) 𝓘(ℝ, SpatialPoint) ∞ coefficients (retract ambient) :=
      ((trivialization.contMDiffAt_iff
        (f := fun other : S => TotalSpace.mk' SpatialPoint (surface.map other) (field other))
        hfieldBase).mp (hfield (retract ambient))).2
    have hcomposed := hcoefficients.comp ambient hretractAt
    have hextension : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun other => TotalSpace.mk' SpatialPoint other (extension other)) ambient := by
      apply (trivialization.contMDiffAt_section_iff hambient.1.2).mpr
      apply hcomposed.congr_of_eventuallyEq
      filter_upwards [trivialization.open_baseSet.mem_nhds hambient.1.2] with other hother
      change (trivialization (TotalSpace.mk' SpatialPoint other
        (trivialization.symmL ℝ other (coefficients (retract other))))).2 = coefficients (retract other)
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ trivialization hother]
      exact trivialization.continuousLinearMapAt_symmL hother _
    exact hextension.contMDiffWithinAt
  · have himage : ∀ᶠ other in 𝓝 point, surface.map other ∈ trivialization.baseSet :=
      surface.smoothEmbedding.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (trivialization.open_baseSet.mem_nhds htrivialBase)
    filter_upwards [hretractEq, himage] with other hother himageOther
    change trivialization.symmL ℝ (surface.map other)
      (coefficients (retract (surface.map other))) = field other
    rw [hother]
    change trivialization.symmL ℝ (surface.map other)
      ((trivialization (TotalSpace.mk' SpatialPoint (surface.map other) (field other))).2) = field other
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ trivialization himageOther]
    exact trivialization.symmL_continuousLinearMapAt himageOther _

end

end JSPPenrose.EmbeddedSurface
