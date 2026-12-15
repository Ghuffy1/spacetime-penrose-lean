import JSPPenrose.AMOuterTangency

/-! A trapped-region filling property forbids two limiting sheets at a frontier point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Sheets

variable {E : Set SpatialPoint} {B : ℕ → Set SpatialPoint} {p z : SpatialPoint}
    {A C : Seq} {a b c : Field} {x y : ℕ → SpatialPoint}
    {i j u v : ℕ → ℕ} {e l : I} {r R ρ s α δ : ℝ}
    {d : SpatialPoint →L[ℝ] ℝ}

theorem Plate.no_touch (h : Plate p B i e r A a) (k : Plate p B j l R C c)
    (hp : p ∈ frontier E) (hi : ∀ n, B n ⊆ interior E) (hf : Fills E p)
    (hd : ∀ n m, Disjoint (B (i n)) (B (j m)))
    (hs : |s| = 1) (hs' : ∃ᶠ n in atTop, 0 < s * A n p)
    (hy : Tendsto y atTop (𝓝 p)) (h₀ : ∀ᶠ m in atTop, C m (y m) = 0)
    (hy' : ∀ᶠ m in atTop, 0 < s * a (y m)) : False := by
  obtain ⟨ρ,hρ,hR,hz⟩ := h.separate k hd hy h₀ hy'
  let d := s • fderiv ℝ a p
  have hd' : HasFDerivAt (fun z => s * a z) d p := h.smooth.diff.hasFDerivAt.const_mul s
  have he : |d (spatialDirection e)| = 1 := by
    change |s * pd e a p| = 1
    rw [h.direction,mul_one,hs]
  have hs0 : s ≠ 0 := abs_pos.mp (by rw [hs]; norm_num)
  have hm := h.limit_sign k hρ hR hz
  have hc := k.tangent hd' hm
  have hα : d (spatialDirection l) ≠ 0 := by
    intro hne
    rw [hne] at hc
    simp only [zero_mul] at hc
    have hzero := hc.fderiv
    rw [fderiv_const_apply] at hzero
    rw [← hzero] at he
    norm_num at he
  have hh := k.opposite hd' (by simp [h.zero]) hα
    (hz.mono fun _ hn => hn p (mem_closedBall_self hρ.le)) (k.off hi hp)
  obtain ⟨δ,hδ,hfill⟩ := hf d e he
  obtain ⟨r₁,hr₁,h₁⟩ := h.caps hi hd' hs0 hδ
  obtain ⟨r₂,hr₂,h₂⟩ := k.caps hi hc hα hδ
  let t := min δ (min r₁ r₂)
  have ht : 0 < t := lt_min hδ (lt_min hr₁ hr₂)
  obtain ⟨n,hn,hcap⟩ := (hs'.and_eventually (h₁ t ht
    ((min_le_right _ _).trans (min_le_left _ _)))).exists
  obtain ⟨m,hneg,hcap'⟩ := (hh.and (h₂ t ht
    ((min_le_right _ _).trans (min_le_right _ _)))).exists
  exact hp.2 (hfill t ht (min_le_left _ _) _ _ hcap' hcap p (mem_ball_self ht) hneg hn)

theorem exists_sheet (hp : p ∈ frontier E) (hi : ∀ n, B n ⊆ interior E)
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (hf : Fills E p) (ha : Accumulates B E p)
    (hc : Captures B p) :
    ∃ a : Field, Germ a p ∧ fderiv ℝ a p ≠ 0 ∧
      ∀ᶠ z in 𝓝 p, z ∈ frontier E → a z = 0 := by
  let even := fun n : ℕ => 2*n
  let odd := fun n : ℕ => 2*n+1
  have he : Tendsto even atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have ho : Tendsto odd atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id
  obtain ⟨i,hi',x,hx,hm⟩ := ha univ isOpen_univ
    (subset_closure ⟨mem_univ _,hp⟩) even he
  obtain ⟨u,_,e,r,A,a,h,_⟩ := hc (he.comp hi') hx (fun n => (hm n).1)
  refine ⟨a,h.smooth,?_,?_⟩
  · intro hz
    have he' := h.direction
    simp [pd,partialDerivative,hz] at he'
  obtain ⟨s,hs,hf'⟩ := h.sign hi hp
  have hside := h.one_side hi hf hs hf'
  let V := interior {z | 0 < s * a z}
  have hn : p ∉ closure (V ∩ frontier E) := by
    intro hcl
    obtain ⟨j,hj,y,hy,hy'⟩ := ha V isOpen_interior hcl odd ho
    obtain ⟨v,hv,l,R,C,c,k,hc'⟩ := hc (ho.comp hj) hy (fun m => (hy' m).1)
    refine h.no_touch k hp hi hf ?_ hs hf' (hy.comp hv.tendsto_atTop) hc'
      (Eventually.of_forall fun m => interior_subset (hy' (v m)).2)
    exact fun n m => hd (by simp only [Function.comp_apply,even,odd]; omega)
  filter_upwards [hside,h.smooth.near,isClosed_closure.isOpen_compl.mem_nhds hn]
    with z hz hg hne hfront
  have h₁ : 0 ≤ s * a z := le_of_not_gt fun h' => hfront.2 (hz h')
  have h₂ : s * a z ≤ 0 := by
    by_contra! hy
    have hcont := (continuousAt_const.mul hg.smooth.continuousAt).eventually (lt_mem_nhds hy)
    exact hne (subset_closure ⟨mem_interior_iff_mem_nhds.mpr hcont,hfront⟩)
  exact (mul_eq_zero.mp (le_antisymm h₂ h₁)).resolve_left
    (abs_pos.mp (by rw [hs]; norm_num))

end Sheets

end JSPPenrose.AMOuter.Curvature
