import JSPPenrose.AMOuterOnGraph
import JSPPenrose.AMOuterMaxJet
import JSPPenrose.AMOuterElementaryJet

/-! Orders of growth measured along a shrinking sequence of scales. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

structure Scale where
  factor : ℕ → ℝ
  positive : ∀ n, 0 < factor n
  zero : Tendsto factor atTop (𝓝 0)

instance : CoeFun Scale (fun _ => ℕ → ℝ) where
  coe := Scale.factor

def Weight (S : Scale) (k : ℕ) (F : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, |S n ^ k * F n| ≤ C

variable {S : Scale} {F G : ℕ → ℝ} {a b c k q j : ℕ} {K : ℝ}

theorem bounded (S : Scale) (h : ∀ᶠ n in atTop, |F n| ≤ K) : Weight S 0 F :=
  ⟨|K|,abs_nonneg _,h.mono fun n hn => by rw [pow_zero,one_mul]; exact hn.trans (le_abs_self K)⟩

theorem fixed (S : Scale) (x : ℝ) : Weight S 0 (fun _ => x) :=
  bounded S (K:=|x|) (Eventually.of_forall fun _ => le_rfl)

theorem Weight.bound (h : Weight S 0 F) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, |F n| ≤ C := by
  simpa only [Weight,pow_zero,one_mul] using h

theorem Weight.of_le (h : Weight S a F) (he : ∀ᶠ n in atTop, |G n| ≤ |F n|) :
    Weight S a G := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,he] with n hn hg
  rw [abs_mul] at hn ⊢
  exact (mul_le_mul_of_nonneg_left hg (abs_nonneg _)).trans hn

theorem Weight.congr (h : Weight S a F) (he : F =ᶠ[atTop] G) : Weight S a G :=
  h.of_le (he.mono fun n hn => (congrArg abs hn).symm.le)

theorem Weight.mono (h : Weight S a F) (hle : a ≤ b) : Weight S b F := by
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,S.zero.eventually (gt_mem_nhds zero_lt_one)] with n hn hs
  have h0 := S.positive n
  have h1 : S n ^ d ≤ 1 := pow_le_one₀ h0.le (le_of_lt hs)
  rw [pow_add,mul_right_comm,abs_mul,abs_of_nonneg (pow_nonneg h0.le d)]
  exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans hn

theorem Weight.add (h : Weight S a F) (k : Weight S a G) :
    Weight S a (fun n => F n + G n) := by
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨D,hD,hd⟩ := k
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hb,hd] with n hn hh
  rw [mul_add]
  exact (abs_add_le _ _).trans (add_le_add hn hh)

theorem Weight.neg (h : Weight S a F) : Weight S a (fun n => - F n) :=
  h.of_le (Eventually.of_forall fun n => by simp)

theorem Weight.sub (h : Weight S a F) (k : Weight S a G) :
    Weight S a (fun n => F n - G n) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem Weight.mul (h : Weight S a F) (k : Weight S b G) :
    Weight S (a+b) (fun n => F n * G n) := by
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨D,hD,hd⟩ := k
  refine ⟨C*D,mul_nonneg hC hD,?_⟩
  filter_upwards [hb,hd] with n hn hh
  rw [pow_add,mul_mul_mul_comm,abs_mul]
  exact mul_le_mul hn hh (abs_nonneg _) hC

theorem Weight.prod (h : Weight S a F) (k : Weight S b G) (hle : a+b ≤ c) :
    Weight S c (fun n => F n * G n) := (h.mul k).mono hle

theorem Weight.pow (h : Weight S a F) (j : ℕ) :
    Weight S (a*j) (fun n => F n ^ j) := by
  induction j with
  | zero => simpa using fixed S 1
  | succ j ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h

theorem Weight.sum {ι : Type*} [Fintype ι] {f : ι → ℕ → ℝ}
    (h : ∀ i, Weight S a (f i)) :
    Weight S a (fun n => ∑ i, f i n) := by
  choose C hc hC using h
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hc i,?_⟩
  filter_upwards [eventually_all.mpr hC] with n hn
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hn i)

theorem Weight.vanish_mul (h : Weight S a F) (hk : Tendsto G atTop (𝓝 0)) :
    Tendsto (fun n => G n * (S n ^ a * F n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g:=fun n => |G n| * C) ?_ ?_
  · filter_upwards [hb] with n hn
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
  · simpa using hk.abs.mul_const C

theorem Weight.vanish (h : Weight S a F) (hk : a < k) :
    Tendsto (fun n => S n ^ k * F n) atTop (𝓝 0) := by
  have hh := (h.mono (b:=k-1) (by omega)).vanish_mul S.zero
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]

end Higher

end JSPPenrose.AMOuter.Curvature
