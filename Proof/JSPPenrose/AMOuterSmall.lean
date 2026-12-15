import JSPPenrose.AMOuterAngle

/-! Vanishing perturbations, including the normalised translation derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

/-- Existence of a limiting jet and translation jet. -/
def Controlled (v : ℕ → V₁) (d f : Seq) : Prop :=
  ∃ b x M e u, J₂ f b x M ∧ J₁ (trans v d f) e u

/-- Perturbation whose full jet and translation jet both vanish. -/
structure Vanish (v : ℕ → V₁) (d f : Seq) : Prop where
  jet : J₂ f 0 0 0
  move : J₁ (trans v d f) 0 0

variable {v : ℕ → V₁} {d f g : Seq} {b c : ℝ} {x u : V₁} {M : V₂}

theorem controlled (h : J₂ f b x M) (k : J₁ (trans v d f) c u) :
    Controlled v d f := ⟨_,_,_,_,_,h,k⟩

theorem Controlled.const {s : ℕ → ℝ} (h : Lim s b) : Controlled v d (fun n _ => s n) :=
  controlled (J₂.const h) (JW.const h).move

theorem Controlled.fixed (b : ℝ) : Controlled v d (fun _ _ => b) :=
  .const tendsto_const_nhds

theorem Controlled.add (h : Controlled v d f) (k : Controlled v d g) :
    Controlled v d (fun n p => f n p + g n p) := by
  obtain ⟨_,_,_,_,_,h1,h2⟩ := h
  obtain ⟨_,_,_,_,_,k1,k2⟩ := k
  exact controlled (h1.add k1) (JW.add ⟨h1.toJ₁,h2⟩ ⟨k1.toJ₁,k2⟩).move

theorem Controlled.sub (h : Controlled v d f) (k : Controlled v d g) :
    Controlled v d (fun n p => f n p - g n p) := by
  obtain ⟨_,_,_,_,_,h1,h2⟩ := h
  obtain ⟨_,_,_,_,_,k1,k2⟩ := k
  exact controlled (h1.sub k1) (JW.sub ⟨h1.toJ₁,h2⟩ ⟨k1.toJ₁,k2⟩).move

theorem Controlled.mul (h : Controlled v d f) (k : Controlled v d g) :
    Controlled v d (fun n p => f n p * g n p) := by
  obtain ⟨_,_,_,_,_,h1,h2⟩ := h
  obtain ⟨_,_,_,_,_,k1,k2⟩ := k
  exact controlled (h1.mul k1) (JW.mul ⟨h1.toJ₁,h2⟩ ⟨k1.toJ₁,k2⟩).move

theorem Controlled.sum {α : Type*} [Fintype α] {F : α → Seq} (h : ∀ i, Controlled v d (F i)) :
    Controlled v d (fun n p => ∑ i, F i n p) := by
  unfold Controlled at h
  choose a x m e y H using h
  exact controlled (J₂.sum fun i => (H i).1)
    (JW.sum (f:=F) (a:=a) (x:=x) (e:=e) (u:=y) fun i => ⟨(H i).1.toJ₁,(H i).2⟩).move

theorem Vanish.ctr (h : Vanish v d f) : Controlled v d f := controlled h.jet h.move

theorem Vanish.transported (h : Vanish v d f) : JW v d f 0 0 0 0 := ⟨h.jet.toJ₁,h.move⟩

theorem Vanish.const {s : ℕ → ℝ} (h : Lim s 0) : Vanish v d (fun n _ => s n) :=
  ⟨J₂.const h,(JW.const h).move⟩

theorem Vanish.congr (h : Vanish v d f) (he : ∀ᶠ n in atTop, f n =ᶠ[𝓝 0] g n) :
    Vanish v d g := ⟨h.jet.congr he,(h.transported.congr he).move⟩

theorem Vanish.add (h : Vanish v d f) (k : Vanish v d g) :
    Vanish v d (fun n p => f n p + g n p) :=
  ⟨(h.jet.add k.jet).rewrite (by simp) (by simp) (by simp),
    (h.transported.add k.transported).move.rewrite (by simp) (by simp)⟩

theorem Vanish.sub (h : Vanish v d f) (k : Vanish v d g) :
    Vanish v d (fun n p => f n p - g n p) :=
  ⟨(h.jet.sub k.jet).rewrite (by simp) (by simp) (by simp),
    (h.transported.sub k.transported).move.rewrite (by simp) (by simp)⟩

theorem Vanish.mul (h : Vanish v d f) (k : Controlled v d g) :
    Vanish v d (fun n p => f n p * g n p) := by
  obtain ⟨_,_,_,_,_,k1,k2⟩ := k
  exact ⟨h.jet.zero_mul k1,(h.transported.zero_mul ⟨k1.toJ₁,k2⟩).move⟩

theorem Vanish.pre (h : Vanish v d f) (k : Controlled v d g) :
    Vanish v d (fun n p => g n p * f n p) :=
  (h.mul k).congr (Eventually.of_forall fun _ => Eventually.of_forall fun _ => mul_comm _ _)

theorem Vanish.sum {α : Type*} [Fintype α] {F : α → Seq} (h : ∀ i, Vanish v d (F i)) :
    Vanish v d (fun n p => ∑ i, F i n p) := by
  have hh := J₂.sum fun i => (h i).jet
  have hm := (JW.sum fun i => (h i).transported).move
  simp only [Finset.sum_const_zero] at hh hm
  exact ⟨hh,hm⟩

end JSPPenrose.AMOuter.Curvature
