import JSPPenrose.BrayHalfRectangleMesh

/-! No separation of bottom and top into two closed barriers missing opposite edges. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Rectangle

open Set Filter Metric
open scoped Topology
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false


theorem no_separation {f : Plane → ℝ} {A B : Set Plane}
    (h₀ : ∀ x : ℝ, f (x,0) = 1) (h₁ : ∀ x : ℝ, f (x,1) = 0)
    (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B)
    (hl : ∀ p ∈ A, p.1 ≠ 1) (hr : ∀ p ∈ B, p.1 ≠ 0)
    (hv : ∀ p, p ∈ A ∨ p ∈ B ∨ f =ᶠ[𝓝 p] fun _ => f p) : False := by
  classical
  obtain ⟨U,V,hu,hv',hau,hbv,hd'⟩ := normal_separation ha hb hd
  let g := U.indicator (fun _ => (1:ℝ))
  have ho (r : ℝ) : IsOpen {p : Plane | p.1 ≠ r} :=
    isOpen_ne_fun continuous_fst continuous_const
  apply crossing (g := g) h₀ h₁
  intro p
  rcases hv p with h|h|h
  · refine ⟨U ∩ {p : Plane | p.1 ≠ 1},hu.inter (ho _),⟨hau h,hl p h⟩,Or.inr ⟨?_,?_,?_⟩⟩
    · intro x hx y hy
      rw [show g x = 1 from indicator_of_mem hx.1 _,show g y = 1 from indicator_of_mem hy.1 _]
    · exact fun _ hx _ => indicator_of_mem hx.1 _
    · exact fun _ hx he => (hx.2 he).elim
  · have hg (x) (hx : x ∈ V) : g x = 0 :=
      indicator_of_notMem (fun h => Set.disjoint_left.mp hd' h hx) _
    refine ⟨V ∩ {p : Plane | p.1 ≠ 0},hv'.inter (ho _),⟨hbv h,hr p h⟩,Or.inr ⟨?_,?_,?_⟩⟩
    · exact fun x hx y hy => (hg x hx.1).trans (hg y hy.1).symm
    · exact fun _ hx he => (hx.2 he).elim
    · exact fun x hx _ => hg x hx.1
  obtain ⟨W,hw,ho,hp⟩ := _root_.mem_nhds_iff.mp h
  refine ⟨W,ho,hp,Or.inl ?_⟩
  exact fun _ hx _ hy => (show f _ = f p from hw hx).trans (show f _ = f p from hw hy).symm

theorem closed_piece {Z : Set Plane} {w : Plane → ℝ}
    (hz : IsClosed Z) (hw : ∀ p ∈ Z, ∀ᶠ y in 𝓝 p, y ∈ Z → w y = w p)
    (P : ℝ → Prop) : IsClosed {x ∈ Z | P (w x)} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  by_cases h : x ∈ Z
  · filter_upwards [hw x h] with y hy
    exact fun hh => hx ⟨h,by rw [← hy hh.1]; exact hh.2⟩
  exact mem_of_superset (hz.isOpen_compl.mem_nhds h) fun _ hy hh => hy hh.1

end JSPPenrose.BrayHalf.Rectangle
