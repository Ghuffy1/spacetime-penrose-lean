import JSPPenrose.AMOuterFirstJet

/-! Full second-order convergence at the centres of the patches. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

structure J₂ (f : Seq) (a : ℝ) (x : V₁) (M : V₂) : Prop extends J₁ f a x where
  derivative : ∀ i, J₁ (der f i) (x i) (M i)

variable {f g : Seq} {a b : ℝ} {x y : V₁} {M N : V₂}

theorem J₂.congr (h : J₂ f a x M) (he : ∀ᶠ n in atTop, f n =ᶠ[𝓝 0] g n) :
    J₂ g a x M :=
  ⟨h.toJ₁.congr he,fun i => (h.derivative i).congr (he.mono fun _ hz => pd_congr hz i)⟩

theorem J₂.rewrite (h : J₂ f a x M) (ha : a = b) (hx : x = y) (hm : M = N) :
    J₂ f b y N := ha ▸ hx ▸ hm ▸ h

theorem J₂.add (h : J₂ f a x M) (k : J₂ g b y N) :
    J₂ (fun n z => f n z + g n z) (a + b) (x + y) (M + N) := by
  refine ⟨h.toJ₁.add k.toJ₁,fun i => ((h.derivative i).add (k.derivative i)).congr ?_⟩
  filter_upwards [h.reg,k.reg] with n hn kn
  exact (hn.near.and kn.near).mono fun _ hp => (pd_add hp.1 hp.2 i).symm

theorem J₂.sub (h : J₂ f a x M) (k : J₂ g b y N) :
    J₂ (fun n z => f n z - g n z) (a - b) (x - y) (M - N) := by
  refine ⟨h.toJ₁.sub k.toJ₁,fun i => ((h.derivative i).sub (k.derivative i)).congr ?_⟩
  filter_upwards [h.reg,k.reg] with n hn kn
  exact (hn.near.and kn.near).mono fun _ hp => (pd_sub hp.1 hp.2 i).symm

theorem J₂.mul (h : J₂ f a x M) (k : J₂ g b y N) :
    J₂ (fun n z => f n z * g n z) (a * b) (b • x + a • y)
      (b • M + a • N + ot x y + ot y x) := by
  refine ⟨h.toJ₁.mul k.toJ₁,fun i => ?_⟩
  have hd := ((h.derivative i).mul k.toJ₁).add (h.toJ₁.mul (k.derivative i))
  refine (hd.rewrite ?_ ?_).congr ?_
  · simp [mul_comm]
  · ext j
    simp [ot]
    ring
  · filter_upwards [h.reg,k.reg] with n hn kn
    exact (hn.near.and kn.near).mono fun _ hp => (pd_mul hp.1 hp.2 i).symm

theorem J₂.const {s : ℕ → ℝ} (h : Lim s a) : J₂ (fun n _ => s n) a 0 0 := by
  refine ⟨.const h,fun i => (J₁.fixed 0).congr <| Eventually.of_forall fun n => ?_⟩
  exact Eventually.of_forall fun z => (pd_const _ _ _).symm

theorem J₂.fixed (a : ℝ) : J₂ (fun _ _ => a) a 0 0 := .const tendsto_const_nhds

theorem J₂.sum {α : Type*} [Fintype α] {f : α → Seq} {a : α → ℝ} {x : α → V₁} {M : α → V₂}
    (h : ∀ i, J₂ (f i) (a i) (x i) (M i)) :
    J₂ (fun n z => ∑ i, f i n z) (∑ i, a i) (∑ i, x i) (∑ i, M i) := by
  refine ⟨J₁.sum fun i => (h i).toJ₁,fun j => ?_⟩
  rw [Finset.sum_apply,Finset.sum_apply]
  apply (J₁.sum (fun i => (h i).derivative j)).congr
  filter_upwards [eventually_all.mpr fun i => (h i).reg] with n hn
  filter_upwards [eventually_all.mpr fun i => (hn i).near] with z hz
  exact (partialDerivative_sum _ (fun i _ => (hz i).diff) j).symm

theorem J₂.unary {φ : ℕ → ℝ → ℝ} {d : Seq} {c e : ℝ}
    (h : J₂ f a x M) (hr : Reg (fun n z => φ n (f n z))) (hv : Lim (fun n => φ n (f n 0)) b)
    (hd : ∀ᶠ n in atTop, ∀ᶠ z in 𝓝 0, HasDerivAt (φ n) (d n z) (f n z))
    (hl : J₁ d c (e • x)) :
    J₂ (fun n z => φ n (f n z)) b (c • x) (c • M + e • ot x x) := by
  refine ⟨h.toJ₁.unary hr hv (hd.mono fun _ hn => hn.self_of_nhds) hl.val,fun i => ?_⟩
  refine ((hl.mul (h.derivative i)).rewrite rfl ?_).congr ?_
  · ext j; simp [ot]; ring
  · filter_upwards [h.reg,hd] with n hn kn
    exact (hn.near.and kn).mono fun _ hp => (pd_unary hp.1 hp.2 i).symm

theorem J₂.zero_mul (h : J₂ f 0 0 0) (k : J₂ g b y N) :
    J₂ (fun n z => f n z * g n z) 0 0 0 := by
  exact (h.mul k).rewrite (by simp) (by simp) (by ext; simp [ot])

theorem J₂.mul_zero (h : J₂ f a x M) (k : J₂ g 0 0 0) :
    J₂ (fun n z => f n z * g n z) 0 0 0 := by
  exact (h.mul k).rewrite (by simp) (by simp) (by ext; simp [ot])

theorem J₂.hlim (h : J₂ f a x M) (i j : I) :
    Lim (fun n => hess (f n) 0 i j) (M i j) := (h.derivative i).pdlim j

end JSPPenrose.AMOuter.Curvature
