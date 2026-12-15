import JSPPenrose.AMOuterSlabContact

/-! Locating a positive excess-height contact in the interior of a compact clipped region. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

namespace Slab
open Sheets

variable {G H A : V₂} {X Y Z : V₁} {D : Background}
    {p z y : SpatialPoint} {e : I} {d : SpatialPoint →L[ℝ] ℝ}
    {a b u f χ : Field} {ν M ρ δ s h t k W β : ℝ}

theorem locate {T : Set SpatialPoint} (hc : IsCompact T) (hu : ContinuousOn u T)
    (hχ : Continuous χ) (hχ₀ : ∀ z ∈ T, 0 ≤ χ z)
    (hk : 0 < k) (hz : z ∈ T) (hh : k < χ z * (u z - h))
    (hi : ∀ y ∈ T, 0 < χ y → h < u y → T ∈ 𝓝 y) :
    ∃ y ∈ T, ∃ t : ℝ, 0 < χ y ∧ χ y * (u y - t) = k ∧
      IsLocalMax (fun v => χ v * (u v - t)) y := by
  let K := T ∩ {y | k ≤ χ y * (u y - h)}
  have hh' : ContinuousOn (fun z => χ z * (u z - h)) T :=
    hχ.continuousOn.mul (hu.sub continuousOn_const)
  have hK : IsCompact K := hc.of_isClosed_subset
    (hh'.preimage_isClosed_of_isClosed hc.isClosed isClosed_Ici) inter_subset_left
  have hz' : z ∈ K := ⟨hz,hh.le⟩
  have hpos (y : SpatialPoint) (hy : y ∈ K) : 0 < χ y := by
    have h1 : k ≤ χ y * (u y - h) := hy.2
    exact pos_of_mul_pos_left (hk.trans_le h1)
      (pos_of_mul_pos_right (hk.trans_le h1) (hχ₀ _ hy.1)).le
  let f := fun y => u y - k / χ y
  have hf : ContinuousOn f K := (hu.mono inter_subset_left).sub
    (continuousOn_const.div hχ.continuousOn (fun y hy => (hpos y hy).ne'))
  obtain ⟨y,hy,hm⟩ := hK.exists_isMaxOn ⟨z,hz'⟩ hf
  have hp := hpos y hy
  have hfy : h < f y := by
    apply lt_of_lt_of_le _ (hm hz')
    unfold f
    rw [lt_sub_comm,div_lt_iff₀ (hpos _ hz'),mul_comm]
    exact hh
  have he : χ y * (u y - f y) = k := by
    unfold f
    rw [sub_sub_cancel,mul_div_cancel₀ _ hp.ne']
  have hy' : k < χ y * (u y - h) :=
    he.symm.trans_lt (mul_lt_mul_of_pos_left (sub_lt_sub_left hfy _) hp)
  have ht := hi y hy.1 hp (sub_pos.mp (pos_of_mul_pos_right (hk.trans hy') hp.le))
  refine ⟨y,hy.1,f y,hp,he,?_⟩
  filter_upwards [ht,hχ.continuousAt.eventually (lt_mem_nhds hp),
    (hh'.continuousAt ht).eventually (lt_mem_nhds hy')] with v hv hv' hv''
  change χ v * (u v - f y) ≤ χ y * (u y - f y)
  have h1 : u v - k / χ v ≤ f y := hm ⟨hv,hv''.le⟩
  rw [he,mul_comm,← le_div_iff₀ hv']
  linarith only [h1]

theorem clip_interior (ha : Cap p univ d δ ρ a) (hb : Cap p univ d δ ρ b)
    (hρ : 0 < ρ) (hδ : δ ≤ 1/4)
    (hcap : ∀ z ∈ closedBall p (2*ρ), a z = 0 ∨ b z = 0 → u z ≤ h) :
    ∀ y ∈ clipped p d ρ a b, 0 < rim p d ρ y → h < u y → clipped p d ρ a b ∈ 𝓝 y := by
  intro y hy hr hu
  have hi := no_truncation ha hb hy hρ hδ
  have hne := mt (hcap y hy.1) (not_le_of_gt hu)
  have hn := caps_near ha hb hi (lt_of_le_of_ne hy.2.1 (fun h => hne (.inl h)))
    (lt_of_le_of_ne hy.2.2.1 (fun h => hne (.inr h.symm)))
  exact (hn.and ((saddle_smooth p d).continuous.continuousAt.eventually
    (ge_mem_nhds (sub_pos.mp hr)))).mono fun _ h => h.1 h.2

end Slab

end Pinning

end JSPPenrose.AMOuter.Curvature
