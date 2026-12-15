import JSPPenrose.CollarSurfaceArea
import JSPPenrose.SmoothEnclosingSurface

/-! Smooth cuts separating a chosen end from the seam of a double. The unbounded open set records which side is outside. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N}
  {Ω D U : Set M} {F : M → N} {L : ℝ≥0}


structure HalfCut (Ω : Set M) (T : SmoothClosedSurface M) : Prop where
  subset : T.carrier ⊆ closure Ω
  outside : ∃ W ⊆ Ω, IsOpen W ∧ IsCompact (closure Ω \ W) ∧
    Disjoint T.carrier W ∧ frontier W ⊆ T.carrier

theorem halfCut_seam {S : ClosedSurface M} (ho : IsOpen Ω) (he : frontier Ω = S.carrier) :
    HalfCut Ω S.toSmoothClosedSurface := by
  have he' : S.toSmoothClosedSurface.carrier = frontier Ω := he.symm
  refine ⟨by rw [he']; exact frontier_subset_closure,Ω,Subset.rfl,ho,?_,?_,he'.ge⟩
  · have h := he
    rw [frontier,ho.interior_eq] at h
    rw [h]
    exact S.isCompact
  · rw [he',frontier,ho.interior_eq]
    exact disjoint_sdiff_left

structure HalfEmbedding (Ω : Set M) (F : M → N) : Prop where
  inj : InjOn F (closure Ω)
  smooth : ∀ p ∈ closure Ω, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ F p
  derivative : ∀ p ∈ closure Ω, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) F p)
  open_image : ∀ A ⊆ Ω, IsOpen A → IsOpen (F '' A)
  closed_image : ∀ A ⊆ closure Ω, IsClosed A → IsClosed (F '' A)
  away : ∀ x ∈ Ω, (𝓡∂ 3).IsInteriorPoint (F x)
  core : IsCompact (F '' Ω)ᶜ

theorem HalfEmbedding.encloses (h : HalfEmbedding Ω F)
    {T : SmoothClosedSurface M} (ht : HalfCut Ω T)
    {V : SmoothClosedSurface N} (hv : V.carrier = F '' T.carrier) :
    V.Encloses ((𝓡∂ 3).boundary N) := by
  obtain ⟨W,hw,ho,hc,hd,hb⟩ := ht.outside
  have he := h.open_image W hw ho
  refine ⟨(F '' W)ᶜ,?_,?_,?_,?_⟩
  · have hi : IsCompact (F '' (closure Ω \ W)) :=
      hc.image_of_continuousOn fun p hp => (h.smooth p hp.1).continuousAt.continuousWithinAt
    refine (h.core.union hi).of_isClosed_subset he.isClosed_compl ?_
    intro x hx
    by_cases hx' : x ∈ F '' Ω
    · obtain ⟨p,hp,rfl⟩ := hx'
      exact Or.inr ⟨p,⟨subset_closure hp,fun h' => hx ⟨p,h',rfl⟩⟩,rfl⟩
    exact Or.inl hx'
  · rintro _ hx ⟨p,hp,rfl⟩
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mp (h.away p (hw hp)) hx
  · rw [hv]
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,hqp⟩
    have heq := h.inj (subset_closure (hw hq)) (ht.subset hp) hqp
    exact disjoint_left.mp hd hp (heq ▸ hq)
  · rw [frontier_compl,frontier,he.interior_eq,hv]
    have hs := h.closed_image _ (closure_mono hw) isClosed_closure
    intro x hx
    obtain ⟨p,hp,rfl⟩ := closure_minimal (image_mono subset_closure) hs hx.1
    exact ⟨p,hb ⟨hp,fun hi => hx.2 ⟨p,interior_subset hi,rfl⟩⟩,rfl⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
