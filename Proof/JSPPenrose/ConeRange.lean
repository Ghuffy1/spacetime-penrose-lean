import JSPPenrose.ConeOpenEmbedding

/-! The developing image fills the full exterior because the radial slabs are compact. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable (c : SmoothCoordinateChart M) (g : SmoothInitialData M)
  {V : SpatialVectorField M} {y : SpatialPoint} {p : M}

namespace Cone
variable (D : Cone M) {δ t : ℝ}

open TopologicalSpace
variable [T2Space M]

open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3600000

namespace EuclideanEnd
variable {D} (J : EuclideanEnd D)

def outside (a : ℝ) := {v : SpatialPoint | a < ‖v‖}

lemma connected_outside {a : ℝ} (ha : 0 ≤ a) : IsPreconnected (outside a) := by
  have h1 : 1 < Module.rank ℝ SpatialPoint := by
    rw [← Module.finrank_eq_rank]
    simp [SpatialPoint,SpatialIndex]
  have h := (show IsPreconnected (Ioi a) from isPreconnected_Ioi).prod
    (isPreconnected_sphere h1 (0 : SpatialPoint) 1)
  let f : ℝ × SpatialPoint → SpatialPoint := fun z => z.1 • z.2
  have hf : Continuous f := continuous_fst.smul continuous_snd
  have heq : outside a = f '' (Ioi a ×ˢ sphere (0:SpatialPoint) 1) := by
    ext v
    constructor
    · intro hv
      have hp := ha.trans_lt (show a < ‖v‖ from hv)
      refine ⟨(‖v‖, ‖v‖⁻¹ • v),⟨hv,?_⟩,smul_inv_smul₀ hp.ne' v⟩
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
        inv_mul_cancel₀ hp.ne']
    · rintro ⟨⟨r,x⟩,⟨hr,hx⟩,rfl⟩
      have he : ‖x‖ = 1 := by simpa [mem_sphere] using hx
      change a < ‖r • x‖
      rwa [norm_smul,Real.norm_of_nonneg (ha.trans (le_of_lt hr)),he,mul_one]
  rw [heq]
  exact h.image f hf.continuousOn

lemma in_range {v : SpatialPoint} (hv : v ∈ closure (Set.range J.limit))
    (hi : v ∈ outside D.a) : v ∈ Set.range J.limit := by
  obtain ⟨l,hl,hl'⟩ := exists_between (show D.a < ‖v‖ from hi)
  have hj : D.a < ‖v‖ + 1 := lt_trans (hl.trans hl') (lt_add_one _)
  have hk := D.slabs l (‖v‖ + 1) hl hj
  have ht : ∀ᶠ z in 𝓝 v, ‖z‖ ∈ Ioo l (‖v‖ + 1) :=
    continuous_norm.continuousAt.eventually (Ioo_mem_nhds hl' (lt_add_one _))
  have hf := (mem_closure_iff_frequently.mp hv).and_eventually ht
  have hc := (hk.image J.embedding.continuous).isClosed
  apply image_subset_range _ (D.R ⁻¹' Icc l (‖v‖ + 1))
  apply hc.mem_of_frequently_of_tendsto _ tendsto_id
  apply hf.mono
  rintro _ ⟨⟨p,rfl⟩,hp⟩
  rw [J.norm_limit] at hp
  exact ⟨p,⟨hp.1.le,hp.2.le⟩,rfl⟩

theorem limit_range [Nonempty M] : Set.range J.limit = outside D.a := by
  have hsub : Set.range J.limit ⊆ outside D.a := by
    rintro _ ⟨p,rfl⟩
    change D.a < ‖J.limit p‖
    rw [J.norm_limit]
    exact D.lt p
  apply Subset.antisymm hsub
  apply (connected_outside D.base).subset_of_closure_inter_subset J.embedding.isOpen_range
  · obtain ⟨v,hv⟩ := range_nonempty J.limit
    exact ⟨v,hsub hv,hv⟩
  exact fun _ h => J.in_range h.1 h.2

end EuclideanEnd
end Cone
end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
