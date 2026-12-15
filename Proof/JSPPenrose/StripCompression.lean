import JSPPenrose.StripControl

/-! Construction of the map required for the smooth enclosing-area comparison from a matching chart and metric estimates. -/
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

variable [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡∂ 3) ∞ N]
  {data : SmoothInitialData M} {base : SmoothInitialData N} {p : M}

variable {γ : X → SurfacePoint → ℝ} {L : ℝ≥0}

variable [T2Space M] [CompactSpace X]

theorem StripControl.off_band (hc : StripControl A H data base γ κ L)
    (g : ℝ → ℝ) (hp : p ∈ closure Ω) (ha : p ∉ A.band) (v : SpatialTangent p) :
    base.tangentNorm (H (A.move g p)) (mfderiv (𝓡∂ 3) (𝓡∂ 3) (H ∘ A.move g) p v) ≤
      (L:ℝ) * data.tangentNorm p v := by
  have he : H ∘ A.move g =ᶠ[𝓝 p] H :=
    (A.move_out_germ ha).mono fun _ hx => congrArg H hx
  rw [he.mfderiv_eq,ContinuousLinearMap.comp_apply]
  exact (strip_cast_norm base he.eq_of_nhds _).trans_le (hc.remote p hp ha v)

theorem StripControl.near (hc : StripControl A H data base γ κ L)
    (a : SmoothMatch A H) (h : StripMap A.B A.d κ g)
    (ho : IsOpen Ω) (hb : frontier Ω ⊆ interior A.band) (hp : p ∈ closure Ω) :
    ∀ᶠ x in 𝓝 p, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) 1 (H ∘ A.move g) x ∧
      ∀ v, base.tangentNorm (H (A.move g x)) (mfderiv (𝓡∂ 3) (𝓡∂ 3) (H ∘ A.move g) x v) ≤
        (L:ℝ) * data.tangentNorm x v := by
  have hu : ∀ᶠ x in 𝓝 p, x ∈ closure Ω ∨ x ∈ interior A.band := by
    by_cases hi : p ∈ Ω
    · exact (ho.eventually_mem hi).mono fun _ hx => Or.inl (subset_closure hx)
    have hf : p ∈ frontier Ω := ⟨hp,fun h' => hi (interior_subset h')⟩
    exact (isOpen_interior.eventually_mem (hb hf)).mono fun _ hx => Or.inr hx
  have hs := (a.smooth h p hp).of_le (show (1:ℕ∞ω) ≤ (⊤:ℕ∞) by simp)
  filter_upwards [hu,(contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hs] with x hx hx'
  refine ⟨hx',?_⟩
  by_cases ht : x ∈ A.band
  · exact hc.on_band a h hx ht
  exact hc.off_band g (hx.resolve_right fun h' => ht (interior_subset h')) ht

variable [T2Space N]

theorem StripControl.compression (hc : StripControl A H data base γ κ L)
    (a : SmoothMatch A H) (ho : IsOpen Ω) (hb : frontier Ω ⊆ interior A.band) :
    ∃ F, Compression data base Ω F L := by
  obtain ⟨g,hg⟩ := strip_map_exists A.left A.right hc.lapse
  exact ⟨_,a.embedding hg ho,hc.positive,fun _ hp => hc.near a hg ho hb hp⟩

theorem StripControl.area (hc : StripControl A H data base γ κ L)
    (a : SmoothMatch A H) (ho : IsOpen Ω) (hb : frontier Ω ⊆ interior A.band)
    {S : ClosedSurface M} (hs : frontier Ω = S.carrier) :
    base.minimumSmoothEnclosingArea ≤ (L:ℝ)^2 * halfArea data Ω := by
  obtain ⟨_,h⟩ := hc.compression a ho hb
  exact h.area ho hs

end JSPPenrose.FixedProfileJet.ExhaustionData
