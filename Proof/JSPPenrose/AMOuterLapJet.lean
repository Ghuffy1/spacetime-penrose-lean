import JSPPenrose.AMOuterLaplace

/-! Convergence under an elliptic contraction. Full fourth derivatives need not converge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

structure JL (R : ℕ → V₂) (f : Seq) (a : ℝ) (x : V₁) (l : ℝ) : Prop extends J₁ f a x where
  ll : Lim (fun n => lap (R n) (f n)) l

variable {R : ℕ → V₂} {f g : Seq} {a b l m : ℝ} {x y : V₁} {M : V₂}

theorem J₂.lap (h : J₂ f a x M) (hr : Coeff R) : JL R f a x (tr M) :=
  ⟨h.toJ₁,d₂_limit hr h.hlim⟩

theorem JL.rewrite (h : JL R f a x l) (ha : a = b) (hx : x = y) (hl : l = m) :
    JL R f b y m := ha ▸ hx ▸ hl ▸ h

theorem JL.congr (h : JL R f a x l) (he : ∀ᶠ n in atTop, f n =ᶠ[𝓝 0] g n) :
    JL R g a x l := by
  refine ⟨h.toJ₁.congr he,h.ll.congr' ?_⟩
  filter_upwards [he] with n hn
  apply congrArg (d₂ (R n))
  exact funext fun i => funext fun j => (pd_congr (pd_congr hn i) j).self_of_nhds

theorem JL.add (h : JL R f a x l) (k : JL R g b y m) :
    JL R (fun n z => f n z + g n z) (a + b) (x + y) (l + m) := by
  refine ⟨h.toJ₁.add k.toJ₁,(h.ll.add k.ll).congr' ?_⟩
  filter_upwards [h.reg,k.reg] with n hn kn
  rw [lap,lap,lap,hess_add hn kn,d₂_add_right]

theorem JL.sub (h : JL R f a x l) (k : JL R g b y m) :
    JL R (fun n z => f n z - g n z) (a - b) (x - y) (l - m) := by
  refine ⟨h.toJ₁.sub k.toJ₁,(h.ll.sub k.ll).congr' ?_⟩
  filter_upwards [h.reg,k.reg] with n hn kn
  rw [lap,lap,lap,hess_sub hn kn,d₂_sub_right]

theorem JL.mul (h : JL R f a x l) (k : JL R g b y m) (hr : Coeff R) :
    JL R (fun n z => f n z * g n z) (a * b) (b • x + a • y) (b*l + a*m + 2*d₁ x y) := by
  have ht := (((k.val.mul h.ll).add (h.val.mul k.ll)).add
    (lap_of_ot hr h.toJ₁ k.toJ₁)).add (lap_of_ot hr k.toJ₁ h.toJ₁)
  rw [d₁_comm y x] at ht
  refine ⟨h.toJ₁.mul k.toJ₁,?_⟩
  rw [two_mul,← add_assoc]
  refine ht.congr' ?_
  filter_upwards [h.reg,k.reg] with n hn kn
  simp only [lap,hess_mul hn kn,d₂_add_right,d₂_smul_right]

theorem JL.const {s : ℕ → ℝ} (h : Lim s a) : JL R (fun n _ => s n) a 0 0 := by
  refine ⟨.const h,?_⟩
  simp [Lim,lap,d₂,d₁,hess,grad,pd_const,show ∀ (c : ℝ) i, pd i (fun _ => c) = fun _ => 0
    from fun _ _ => funext (pd_const _ _)]

theorem JL.fixed (a : ℝ) : JL R (fun _ _ => a) a 0 0 := .const tendsto_const_nhds

theorem JL.sum {α : Type*} [Fintype α] {f : α → Seq} {a : α → ℝ} {x : α → V₁} {l : α → ℝ}
    (h : ∀ i, JL R (f i) (a i) (x i) (l i)) :
    JL R (fun n z => ∑ i, f i n z) (∑ i, a i) (∑ i, x i) (∑ i, l i) := by
  refine ⟨J₁.sum fun i => (h i).toJ₁,(tendsto_finsetSum _ fun i _ => (h i).ll).congr' ?_⟩
  filter_upwards [eventually_all.mpr fun i => (h i).reg] with n hn
  simp only [lap,hess_sum hn,d₂_sum]

theorem JL.mul_zero (h : JL R f a x l) (k : JL R g 0 0 0) (hr : Coeff R) :
    JL R (fun n z => f n z * g n z) 0 0 0 := by simpa [d₁] using h.mul k hr

theorem JL.zero_mul (h : JL R f 0 0 0) (k : JL R g b y m) (hr : Coeff R) :
    JL R (fun n z => f n z * g n z) 0 0 0 := by simpa [d₁] using h.mul k hr

end JSPPenrose.AMOuter.Curvature
