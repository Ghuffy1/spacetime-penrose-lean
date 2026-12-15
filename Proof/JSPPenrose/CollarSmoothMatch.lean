import JSPPenrose.CollarMatch

/-! Smoothness of the exterior identification and the collar map, including at the boundary of the identity region. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


variable {M N X : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
  {Ω : Set M} {g : ℝ → ℝ} {κ : ℝ}

variable {A : CollarStrip Ω X} {H : OpenPartialHomeomorph M N}

local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
variable [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace (EuclideanHalfSpace 3) N]
  [ChartedSpace SurfacePoint X]

structure SmoothMatch (A : CollarStrip Ω X) (H : OpenPartialHomeomorph M N) : Prop
    extends ExteriorMatch A H where
  coord : ContMDiffOn (𝓡∂ 3) 𝓟₃ ∞ A.e A.e.source
  reverse : ContMDiffOn 𝓟₃ (𝓡∂ 3) ∞ A.e.symm A.e.target
  forward : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ H H.source
  backward : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ H.symm H.target
  inside : ∀ p ∈ H.source, (𝓡∂ 3).IsInteriorPoint (H p)

variable [T2Space M] [CompactSpace X]

theorem SmoothMatch.smooth_move (a : SmoothMatch A H) (h : StripMap A.B A.d κ g)
    (p : M) (hp : p ∈ closure Ω) : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (A.move g) p := by
  by_cases ha : p ∈ A.band
  · have he := a.coord.contMDiffAt (A.e.open_source.mem_nhds (A.mem_iff.mp ha).1)
    have hi := a.reverse.contMDiffAt (A.e.open_target.mem_nhds (A.box (A.move_mem h ha)))
    apply ContMDiffAt.congr_of_eventuallyEq _ (A.move_germ h hp ha)
    exact hi.comp p ((h.smooth_prod (A.e p)).comp p he)
  exact contMDiffAt_id.congr_of_eventuallyEq (A.move_out_germ ha)

theorem SmoothMatch.smooth (a : SmoothMatch A H) (h : StripMap A.B A.d κ g)
    (p : M) (hp : p ∈ closure Ω) : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (H ∘ A.move g) p :=
  (a.forward.contMDiffAt (H.open_source.mem_nhds (a.in_region h hp))).comp p
    (a.smooth_move h p hp)

theorem SmoothMatch.closes [T2Space N] (a : SmoothMatch A H) (h : StripMap A.B A.d κ g)
    (T : Set M) (ht : T ⊆ closure Ω) (hc : IsClosed T) : IsClosed ((H ∘ A.move g) '' T) := by
  have he : (H ∘ A.move g) '' T = (H ∘ A.move g) '' (T ∩ A.band) ∪ H '' (T ∩ A.far) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      by_cases ha : p ∈ A.band
      · exact Or.inl ⟨p,⟨hp,ha⟩,rfl⟩
      exact Or.inr ⟨p,⟨hp,ht hp,fun h' => ha (interior_subset h')⟩,
        congrArg H (A.move_out ha).symm⟩
    · rintro (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
      · exact ⟨p,hp.1,rfl⟩
      exact ⟨p,hp.1,congrArg H (A.move_fixed h hp.2.1 hp.2.2)⟩
  rw [he]
  exact ((A.compact.inter_left hc).image_of_continuousOn
    (show ContinuousOn (H ∘ A.move g) (T ∩ A.band) from fun p hp =>
      (a.smooth h p (ht hp.1)).continuousAt.continuousWithinAt)).isClosed.union
    (a.closed_far T hc)

end JSPPenrose.FixedProfileJet.ExhaustionData
