import JSPPenrose.LocalSmoothScalarExtension
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Global extension of a scalar function on a compact embedded surface. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Surf

open Bundle FiberBundle Filter Manifold Module Set
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]


theorem extend_scalar [T2Space M] [SigmaCompactSpace M] [CompactSpace S]
    (Y : EmbeddedSurface M S) {f : S → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ f) :
    ∃ g : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g ∧ ∀ p, g (Y.map p) = f p := by
  classical
  let W := fun x : M => {a : ℝ | ∀ p, Y.map p = x → a = f p}
  have hc (x) : Convex ℝ (W x) := by
    intro a ha b hb u v _ _ huv p hp
    rw [ha p hp,hb p hp,← add_smul,huv,one_smul]
  have hl (x : M) : ∃ V ∈ 𝓝 x, ∃ g : M → ℝ, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g V ∧
      ∀ y ∈ V, g y ∈ W y := by
    by_cases hx : x ∈ range Y.map
    · obtain ⟨p,rfl⟩ := hx
      obtain ⟨g,hg,_,he⟩ := Y.exists_global_smooth_local_scalar_extension f hf p
      obtain ⟨V,hV,hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
        (Y.smoothEmbedding.isEmbedding.isInducing.image_mem_nhdsWithin he)
      refine ⟨V,hV,g,hg.contMDiffOn,?_⟩
      intro y hy z hz
      obtain ⟨q,hq,heq⟩ := hs ⟨hy,⟨z,hz⟩⟩
      have h := Y.smoothEmbedding.isEmbedding.injective (heq.trans hz.symm)
      subst q
      subst y
      exact hq
    refine ⟨(range Y.map)ᶜ,Y.closed_range.isOpen_compl.mem_nhds hx,fun _ => 0,
      contMDiffOn_const,?_⟩
    intro y hy z hz
    exact (hy ⟨z,hz⟩).elim
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (𝓡∂ 3) hc hl
  exact ⟨g,g.contMDiff,fun p => hg _ p rfl⟩

end JSPPenrose.BrayHalf.Surf
