module

public import JSPPenrose.LocalSmoothAlongExtension
public import JSPPenrose.SurfaceNormalField
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
A smooth vector field along a compact embedded surface has a globally
smooth ambient extension with compact support. The value along the
surface is exact. Local extensions are combined in the affine singleton
constraint using the vector-bundle partition-of-unity theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [CompactSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem exists_compact_smooth_ambient_extension (surface : EmbeddedSurface M S)
    (field : ∀ point : S, SpatialTangent (surface.map point))
    (hfield : ContMDiff (𝓡 2) (𝓡∂ 3).tangent ∞
      (fun point => TotalSpace.mk' SpatialPoint (surface.map point) (field point))) :
    ∃ extension : SpatialVectorField M,
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun point => TotalSpace.mk' SpatialPoint point (extension point)) ∧
      IsCompact (closure {point : M | extension point ≠ 0}) ∧
      ∀ point : S, extension (surface.map point) = field point := by
  classical
  let baseSurface := range surface.map
  have hbaseClosed : IsClosed baseSurface := surface.closed_range
  let prescribed : ∀ ambient : M, Set (SpatialTangent ambient) := fun ambient =>
    {value | ∀ point : S, ∀ hequal : surface.map point = ambient, hequal ▸ field point = value}
  have hconvex : ∀ ambient, Convex ℝ (prescribed ambient) := by
    intro ambient
    by_cases hsurface : ambient ∈ baseSurface
    · obtain ⟨point, rfl⟩ := hsurface
      have hequal : prescribed (surface.map point) = {field point} := by
        ext value
        constructor
        · intro hvalue
          exact (hvalue point rfl).symm
        · intro hvalue other hequal
          have hpoint : other = point := surface.smoothEmbedding.isEmbedding.injective hequal
          subst other
          simpa only [Set.mem_singleton_iff] using hvalue.symm
      rw [hequal]
      exact convex_singleton _
    · have hequal : prescribed ambient = univ := by
        ext value
        simp only [Set.mem_univ, iff_true]
        intro point hequal
        exact False.elim (hsurface ⟨point, hequal⟩)
      rw [hequal]
      exact convex_univ
  have hlocal : ∀ ambient : M, ∃ neighborhood ∈ 𝓝 ambient, ∃ extension : SpatialVectorField M,
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
        (fun other => TotalSpace.mk' SpatialPoint other (extension other)) neighborhood ∧
      ∀ other ∈ neighborhood, extension other ∈ prescribed other := by
    intro ambient
    by_cases hsurface : ambient ∈ baseSurface
    · obtain ⟨point, rfl⟩ := hsurface
      obtain ⟨domain, extension, hopen, hbase, hsmooth, hagrees⟩ :=
        surface.exists_smooth_open_ambient_extension field hfield point
      have hagreesImage := surface.smoothEmbedding.isEmbedding.isInducing.image_mem_nhdsWithin hagrees
      obtain ⟨allowed, hallowed, hallowedSubset⟩ :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hagreesImage
      refine ⟨domain ∩ allowed, inter_mem (hopen.mem_nhds hbase) hallowed,
        extension, hsmooth.mono inter_subset_left, ?_⟩
      intro other hother original horiginal
      have himage : other ∈ surface.map '' {point | extension (surface.map point) = field point} :=
        hallowedSubset ⟨hother.2, ⟨original, horiginal⟩⟩
      obtain ⟨selected, hselected, hselectedImage⟩ := himage
      have hsame : selected = original := surface.smoothEmbedding.isEmbedding.injective
        (hselectedImage.trans horiginal.symm)
      subst selected
      subst other
      exact hselected.symm
    · refine ⟨baseSurfaceᶜ, hbaseClosed.isOpen_compl.mem_nhds hsurface,
        (fun _ => 0), contMDiffOn_zeroSection ℝ (SpatialTangent : M → Type _), ?_⟩
      intro other hother original horiginal
      exact False.elim (hother ⟨original, horiginal⟩)
  obtain ⟨global, hglobal⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (𝓡∂ 3) (SpatialTangent : M → Type _) prescribed hconvex hlocal
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨container, hcontainer, hinside, _⟩ :=
    exists_compact_between surface.compact_range isOpen_univ (subset_univ _)
  obtain ⟨cutoff, hone, hzero, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (𝓡∂ 3) hbaseClosed hinside (n := (⊤ : ℕ∞))
  let extension : SpatialVectorField M := fun point => cutoff point • global point
  refine ⟨extension, cutoff.contMDiff.smul_section global.contMDiff, ?_, ?_⟩
  · apply hcontainer.of_isClosed_subset isClosed_closure
    apply hcontainer.isClosed.closure_subset_iff.mpr
    intro point hpoint
    by_contra houtside
    exact hpoint (by simp only [extension, hzero point houtside, zero_smul])
  · intro point
    have hcutoff : cutoff (surface.map point) = 1 :=
      hone.self_of_nhdsSet _ ⟨point, rfl⟩
    have hvalue := hglobal (surface.map point) point rfl
    change cutoff (surface.map point) • global (surface.map point) = field point
    rw [hcutoff, one_smul, ← hvalue]

namespace UnitNormalField

variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem value_smooth (normal : surface.UnitNormalField data) :
    ContMDiff (𝓡 2) (𝓡∂ 3).tangent ∞
      (fun point => TotalSpace.mk' SpatialPoint (surface.map point) (normal.value point)) := by
  intro point
  have hcomposed := (normal.extension_smooth point).comp point surface.smoothEmbedding.contMDiff.contMDiffAt
  apply hcomposed.congr_of_eventuallyEq
  filter_upwards [normal.extension_agrees point] with other hother
  simp only [Function.comp_apply, hother]

end UnitNormalField

end

end JSPPenrose.EmbeddedSurface
