import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.UnitInterval

/-! Path lifting up to a specified time. To continue across one
evenly covered neighborhood, keep the sheet coordinate fixed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Patch
open Set Filter Bundle Topology
open scoped unitInterval

namespace SphereLift

variable {E X A C : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace C] {f : E → X} {F : I × A → X}
    {e y z : E} {a : A} {t u : I}

def Ends (f : E → X) (F : I × A → X) (e : E) (a : A) (t : I) (y : E) : Prop :=
  ∃ l : I → E, ContinuousOn l (Icc 0 t) ∧
    (∀ s ∈ Icc 0 t, f (l s) = F (s,a)) ∧ l 0 = e ∧ l t = y

omit [TopologicalSpace X] [TopologicalSpace A] in
theorem Ends.proj (h : Ends f F e a t y) : f y = F (t,a) := by
  obtain ⟨l,_,hl,_,rfl⟩ := h
  exact hl t ⟨bot_le,le_rfl⟩

omit [TopologicalSpace A] in
theorem Ends.unique (hf : IsCoveringMap f) (h : Ends f F e a t y)
    (h' : Ends f F e a t z) : y = z := by
  obtain ⟨l,hc,hl,h₀,rfl⟩ := h
  obtain ⟨g,hd,hg,g₀,rfl⟩ := h'
  have he : EqOn (f ∘ l) (f ∘ g) (Icc 0 t) :=
    fun s hs => (hl s hs).trans (hg s hs).symm
  exact hf.eqOn_of_comp_eqOn isPreconnected_Icc hc hd he
    (left_mem_Icc.mpr bot_le) (h₀.trans g₀.symm) (right_mem_Icc.mpr bot_le)

def follow (q : Trivialization C f) (x : X) (y : E) := q.invFun (x,(q y).2)

theorem follow_continuousOn {U : Set A} {g : A → X} {k : A → E} (q : Trivialization C f)
    (hg : ContinuousOn g U) (hk : ContinuousOn k U)
    (hg' : ∀ a ∈ U, g a ∈ q.baseSet) (hk' : ∀ a ∈ U, f (k a) ∈ q.baseSet) :
    ContinuousOn (fun a => follow q (g a) (k a)) U := by
  have hq : ContinuousOn (q ∘ k) U :=
    q.continuousOn_toFun.comp hk (fun a ha => q.mem_source.mpr (hk' a ha))
  exact q.continuousOn_invFun.comp (hg.prodMk hq.snd)
    (fun a ha => q.mem_target.mpr (hg' a ha))

theorem Ends.extend (h : Ends f F e a t y) (hF : Continuous F) (htu : t ≤ u)
    (q : Trivialization C f) (hq : ∀ s ∈ Icc t u, F (s,a) ∈ q.baseSet) :
    Ends f F e a u (follow q (F (u,a)) y) := by
  have hy : f y ∈ q.baseSet := h.proj.symm ▸ hq t (left_mem_Icc.mpr htu)
  let g : I → E := fun s => follow q (F (s,a)) y
  have hg : ContinuousOn g (Icc t u) :=
    follow_continuousOn q (hF.comp (Continuous.prodMk_left a)).continuousOn
      continuousOn_const hq (fun _ _ => hy)
  have hgt : g t = y := by
    change q.invFun (F (t,a),(q y).2) = y
    rw [← h.proj]
    exact q.symm_apply_mk_proj (q.mem_source.mpr hy)
  obtain ⟨l,hc,hl,h₀,ht⟩ := h
  let w := fun s => if s ≤ t then l s else g s
  have hw₁ : EqOn w l (Icc 0 t) := fun _ hs => ite_eq_left hs.2
  have hw₂ : EqOn w g (Icc t u) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl|h
    · exact (ite_eq_left le_rfl).trans (ht.trans hgt.symm)
    exact ite_eq_right h.not_ge
  refine ⟨w,?_,?_,(hw₁ (left_mem_Icc.mpr bot_le)).trans h₀,hw₂ (right_mem_Icc.mpr htu)⟩
  · rw [← Icc_union_Icc_eq_Icc (show (0:I) ≤ t from bot_le) htu]
    exact (hc.congr hw₁).union_of_isClosed (hg.congr hw₂) isClosed_Icc isClosed_Icc
  intro s hs
  rcases le_total s t with h|h
  · rw [hw₁ ⟨hs.1,h⟩]
    exact hl s ⟨hs.1,h⟩
  rw [hw₂ ⟨h,hs.2⟩]
  exact q.proj_symm_apply' (hq s ⟨h,hs.2⟩)

end SphereLift

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Patch
