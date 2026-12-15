import JSPPenrose.BrayRoundPath

/-! The endpoints of lifts of a continuous family of paths with fixed
initial point vary continuously. A finite subdivision at one parameter
works throughout a neighborhood of that parameter by the tube lemma. -/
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

theorem neighborhood (hf : IsCoveringMap f) (x : X) :
    ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ ∀ y : E, f y ∈ U →
      ∃ q : Trivialization (f ⁻¹' {x}) f, U = q.baseSet := by
  refine ⟨_,(hf x).2.choose_spec.1,(hf x).2.choose_spec.2.1,fun y hy => ?_⟩
  let : Nonempty (f ⁻¹' {x}) := ⟨((hf x).2.choose_spec.2.2.2.choose ⟨y,hy⟩).2⟩
  exact ⟨(hf x).toTrivialization,rfl⟩

theorem local_endpoints (hf : IsCoveringMap f) (hF : Continuous F)
    (h₀ : ∀ b, F (0,b) = f e) (a : A) :
    ∃ N ∈ 𝓝 a, ∃ k : A → E, ContinuousOn k N ∧ ∀ b ∈ N, Ends f F e b 1 (k b) := by
  choose U hx ho hq using neighborhood hf
  obtain ⟨t,ht₀,hm,⟨m,hmax⟩,hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun x => (ho x).preimage (hF.comp (Continuous.prodMk_left a)))
    (fun s _ => mem_iUnion.mpr ⟨F (s,a),hx _⟩)
  suffices ∀ n : ℕ, ∃ N ∈ 𝓝 a, ∃ k : A → E, ContinuousOn k N ∧
      ∀ b ∈ N, Ends f F e b (t n) (k b) by
    simpa only [hmax m le_rfl] using this m
  intro n
  induction n with
  | zero =>
    rw [ht₀]
    refine ⟨univ,univ_mem,fun _ => e,continuousOn_const,fun b _ =>
      ⟨fun _ => e,continuousOn_const,?_,rfl,rfl⟩⟩
    intro s h
    rw [Icc_self,mem_singleton_iff] at h
    exact h.symm ▸ (h₀ b).symm
  | succ n ih =>
    obtain ⟨N,hN,k,hk,hL⟩ := ih
    obtain ⟨x,hsx⟩ := hs n
    have htu := hm n.le_succ
    have hka := (hL a (mem_of_mem_nhds hN)).proj
    obtain ⟨q,hU⟩ := hq x (k a) (by rw [hka]; exact hsx (left_mem_Icc.mpr htu))
    have hI : Icc (t n) (t (n+1)) ×ˢ {a} ⊆ F ⁻¹' q.baseSet := by
      rintro ⟨s,b⟩ ⟨h,ha⟩
      change b = a at ha
      subst b
      rw [← hU]
      exact hsx h
    obtain ⟨J,V,_,hV,hJ,ha,hbox⟩ := generalized_tube_lemma isClosed_Icc.isCompact
      isCompact_singleton (q.open_baseSet.preimage hF) hI
    have hall (b : A) (hb : b ∈ N ∩ V) (s : I) (h : s ∈ Icc (t n) (t (n+1))) :
        F (s,b) ∈ q.baseSet := hbox ⟨hJ h,hb.2⟩
    refine ⟨N ∩ V, inter_mem hN (hV.mem_nhds (singleton_subset_iff.mp ha)),
      fun b => follow q (F (t (n+1),b)) (k b),?_,fun b hb =>
        (hL b hb.1).extend hF htu q (hall b hb)⟩
    refine follow_continuousOn q (hF.comp (Continuous.prodMk_right (t (n+1)))).continuousOn
      (hk.mono inter_subset_left) (fun b hb => hall b hb _ (right_mem_Icc.mpr htu)) ?_
    intro b hb
    rw [(hL b hb.1).proj]
    exact hall b hb _ (left_mem_Icc.mpr htu)

theorem endpoints (hf : IsCoveringMap f) (hF : Continuous F)
    (h₀ : ∀ b, F (0,b) = f e) :
    ∃ k : A → E, Continuous k ∧ ∀ b, Ends f F e b 1 (k b) := by
  choose N hN L hc hl using local_endpoints hf hF h₀
  let k := fun a => L a a
  have hk (b : A) : Ends f F e b 1 (k b) := hl b b (mem_of_mem_nhds (hN b))
  refine ⟨k,continuous_iff_continuousAt.mpr (fun a => ?_),hk⟩
  apply ((hc a).continuousAt (hN a)).congr
  filter_upwards [hN a] with b hb
  exact Ends.unique hf (hl a b hb) (hk b)

end SphereLift

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Patch
