import JSPPenrose.AMOuterDerivatives

/-! First-order limits on a sequence of smooth graph patches. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

abbrev Lim (f : ℕ → ℝ) (a : ℝ) : Prop := Tendsto f atTop (𝓝 a)
abbrev Reg (f : Seq) : Prop := ∀ᶠ n in atTop, Germ (f n) 0
abbrev der (f : Seq) (i : I) : Seq := fun n => pd i (f n)

structure J₁ (f : Seq) (a : ℝ) (x : V₁) : Prop where
  reg : Reg f
  val : Lim (fun n => f n 0) a
  pdlim : ∀ i, Lim (fun n => pd i (f n) 0) (x i)

variable {f g : Seq} {a b : ℝ} {x y : V₁}

theorem J₁.congr (h : J₁ f a x) (he : ∀ᶠ n in atTop, f n =ᶠ[𝓝 0] g n) :
    J₁ g a x := by
  refine ⟨(h.reg.and he).mono fun _ hn => hn.1.congr hn.2,
    h.val.congr' (he.mono fun _ hn => hn.self_of_nhds),fun i => ?_⟩
  exact (h.pdlim i).congr' (he.mono fun _ hn => (pd_congr hn i).self_of_nhds)

theorem J₁.rewrite (h : J₁ f a x) (ha : a = b) (hx : x = y) : J₁ f b y := ha ▸ hx ▸ h

theorem J₁.add (h : J₁ f a x) (k : J₁ g b y) :
    J₁ (fun n z => f n z + g n z) (a + b) (x + y) := by
  refine ⟨(h.reg.and k.reg).mono fun _ hn => hn.1.add hn.2,h.val.add k.val,fun i => ?_⟩
  exact ((h.pdlim i).add (k.pdlim i)).congr' <|
    (h.reg.and k.reg).mono fun _ hn => (pd_add hn.1 hn.2 i).symm

theorem J₁.sub (h : J₁ f a x) (k : J₁ g b y) :
    J₁ (fun n z => f n z - g n z) (a - b) (x - y) := by
  refine ⟨(h.reg.and k.reg).mono fun _ hn => hn.1.sub hn.2,h.val.sub k.val,fun i => ?_⟩
  exact ((h.pdlim i).sub (k.pdlim i)).congr' <|
    (h.reg.and k.reg).mono fun _ hn => (pd_sub hn.1 hn.2 i).symm

theorem J₁.mul (h : J₁ f a x) (k : J₁ g b y) :
    J₁ (fun n z => f n z * g n z) (a * b) (b • x + a • y) := by
  refine ⟨(h.reg.and k.reg).mono fun _ hn => hn.1.mul hn.2,h.val.mul k.val,fun i => ?_⟩
  have ht := ((h.pdlim i).mul k.val).add (h.val.mul (k.pdlim i))
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm b (x i)]
  exact ht.congr' <| (h.reg.and k.reg).mono fun _ hn => (pd_mul hn.1 hn.2 i).symm

theorem J₁.const {s : ℕ → ℝ} (h : Lim s a) : J₁ (fun n _ => s n) a 0 := by
  refine ⟨Eventually.of_forall fun _ => germ_const _ _,h,fun i => ?_⟩
  simp [Lim,pd_const]

theorem J₁.fixed (a : ℝ) : J₁ (fun _ _ => a) a 0 := .const tendsto_const_nhds

theorem J₁.sum {α : Type*} [Fintype α] {f : α → Seq} {a : α → ℝ} {x : α → V₁}
    (h : ∀ i, J₁ (f i) (a i) (x i)) :
    J₁ (fun n z => ∑ i, f i n z) (∑ i, a i) (∑ i, x i) := by
  have he := eventually_all.mpr fun i => (h i).reg
  refine ⟨he.mono fun _ hn => germ_sum hn,tendsto_finsetSum _ fun i _ => (h i).val,fun j => ?_⟩
  rw [Finset.sum_apply]
  refine (tendsto_finsetSum _ fun i _ => (h i).pdlim j).congr' ?_
  filter_upwards [he] with n hn
  exact (partialDerivative_sum _ (fun i _ => (hn i).diff) j).symm

theorem J₁.unary {φ : ℕ → ℝ → ℝ} {r : ℕ → ℝ} {c : ℝ}
    (h : J₁ f a x) (hr : Reg (fun n z => φ n (f n z)))
    (hv : Lim (fun n => φ n (f n 0)) b) (hd : ∀ᶠ n in atTop, HasDerivAt (φ n) (r n) (f n 0))
    (hl : Lim r c) : J₁ (fun n z => φ n (f n z)) b (c • x) := by
  refine ⟨hr,hv,fun i => ?_⟩
  exact (hl.mul (h.pdlim i)).congr' <|
    (h.reg.and hd).mono fun _ hn => (pd_unary hn.1 hn.2 i).symm

theorem J₁.zero_mul (h : J₁ f 0 0) (k : J₁ g b y) :
    J₁ (fun n z => f n z * g n z) 0 0 := by simpa using h.mul k

theorem J₁.mul_zero (h : J₁ f a x) (k : J₁ g 0 0) :
    J₁ (fun n z => f n z * g n z) 0 0 := by simpa using h.mul k

end JSPPenrose.AMOuter.Curvature
