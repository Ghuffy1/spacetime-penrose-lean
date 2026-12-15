import JSPPenrose.ADMFlux

/-! The discrete mass comparison and a sharp sum estimate for capacitary potentials.
The parameter `a` is the value of the conformal factor at infinity. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000

def mass (E a B : ℝ) : ℝ := a^2 * E + 2*a*B

def capacity (a B C : ℝ) : ℝ := a^2 * C + a*B

theorem mass_step {E a b B C : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b ≤ a)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (h : capacity a B C ≤ mass E a B) :
    mass E b (B + (a-b)*C) ≤ mass E a B := by
  have hp : 0 ≤ capacity a B C := by unfold capacity; positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  have hpos : 0 ≤ a-b := sub_nonneg.mpr hab
  have h₁ := mul_nonneg (sq_nonneg (a-b)) (hp.trans h)
  have h₂ := mul_nonneg (show 0 ≤ 2*b*(a-b) by positivity) (sub_nonneg.mpr h)
  unfold capacity mass at *
  linarith only [h₁, h₂]

structure DiscreteCharges (E : ℝ) (n : ℕ) (a B C : ℕ → ℝ) : Prop where
  start : a 0 = 1
  zero : B 0 = 0
  pos : ∀ i ≤ n, 0 < a i
  decrease : ∀ i < n, a (i+1) < a i
  nonneg : ∀ i < n, 0 ≤ C i
  update : ∀ i < n, B (i+1) = B i + (a i - a (i+1))*C i
  comparison : ∀ i < n, capacity (a i) (B i) (C i) ≤ mass E (a i) (B i)

namespace DiscreteCharges
variable {E : ℝ} {n : ℕ} {a B C : ℕ → ℝ} (h : DiscreteCharges E n a B C)
include h

theorem bounds : ∀ i ≤ n, 0 ≤ B i ∧ mass E (a i) (B i) ≤ E := by
  intro i hi
  induction i with
  | zero => simp [h.start, h.zero, mass]
  | succ i ih =>
    have hind := ih (Nat.le_of_succ_le hi)
    have hp := h.pos i (Nat.le_of_succ_le hi)
    have ht := h.decrease i hi
    have hc := h.nonneg i hi
    rw [h.update i hi]
    exact ⟨add_nonneg hind.1 (mul_nonneg (sub_nonneg.mpr ht.le) hc),
      (mass_step hp (h.pos _ hi) ht.le hc hind.1 (h.comparison i hi)).trans hind.2⟩

theorem initial_nonneg (hn : 0 < n) : 0 ≤ E := by
  have hk := h.comparison 0 hn
  rw [h.start,h.zero,capacity,mass] at hk
  linarith only [hk,h.nonneg 0 hn]

theorem coefficient (i : ℕ) (hi : i < n) :
    C i ≤ E/2 + E/2 / (a i)^2 := by
  have hp := h.pos i hi.le
  have hu := (h.bounds i hi.le).2
  have hc := h.comparison i hi
  unfold capacity mass at hu hc
  rw [← sub_le_iff_le_add', le_div_iff₀ (sq_pos_of_pos hp)]
  linarith only [hu,hc]

end DiscreteCharges

/-- Primitive of `min(1,z²/s²)` measured from zero on the positive half-line. -/
def shellPrimitive (z s : ℝ) : ℝ := if s ≤ z then s else 2*z - z^2/s

theorem shellPrimitive_nonneg {s z : ℝ} (hs : 0 < s) (hz : 0 ≤ z) :
    0 ≤ shellPrimitive z s := by
  unfold shellPrimitive
  split
  · exact hs.le
  · rename_i h
    have h₁ := (div_le_iff₀ hs).mpr (show z^2 ≤ z*s by nlinarith)
    linarith

theorem shellPrimitive_le {s z : ℝ} (hs : 0 < s) (_hz : 0 ≤ z) :
    shellPrimitive z s ≤ 2*z := by
  unfold shellPrimitive
  split
  · linarith
  · exact sub_le_self _ (div_nonneg (sq_nonneg _) hs.le)

theorem shellPrimitive_step {s t z : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    (s-t)*min 1 (z^2/s^2) ≤ shellPrimitive z s - shellPrimitive z t := by
  have hs := ht.trans_le hts
  by_cases h : s ≤ z
  · rw [shellPrimitive,ite_eq_left h,shellPrimitive,ite_eq_left (hts.trans h)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (z^2/s^2))
      (sub_nonneg.mpr hts)
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hts)).trans
  rw [shellPrimitive,ite_eq_right h,shellPrimitive]
  split
  · rename_i hk
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr (lt_of_not_ge h).le) (sub_nonneg.mpr hk),
      mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr (show z^2 ≤ s^2 by nlinarith)),
      mul_nonneg (show 0 ≤ z by linarith) (sq_nonneg (s-z))]
  · field_simp
    nlinarith [mul_nonneg (sq_nonneg z) (sq_nonneg (s-t))]

theorem sum_profile {n : ℕ} {a f : ℕ → ℝ} {w z : ℝ}
    (ha : a 0 = 1) (hp : ∀ i ≤ n, 0 < a i)
    (hd : ∀ i < n, a (i+1) < a i) (hw : 0 ≤ w) (hz : 0 ≤ z)
    (hf : ∀ i < n, f i ≤ 1 ∧ f i ≤ w + z^2/(a i)^2) :
    ∑ i ∈ Finset.range n, (a i-a (i+1))*f i ≤ w + 2*z := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, ((a i-a (i+1))*w +
          (shellPrimitive z (a i) - shellPrimitive z (a (i+1)))) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have he := hd i hi'
      have hh := hf i hi'
      have hf' : f i - w ≤ min 1 (z^2/(a i)^2) :=
        le_min (by linarith [hh.1]) (by linarith [hh.2])
      have hk := (mul_le_mul_of_nonneg_left hf' (sub_nonneg.mpr he.le)).trans
        (shellPrimitive_step (hp _ hi') he.le)
      linarith only [hk]
    _ = (a 0 - a n)*w + (shellPrimitive z (a 0) - shellPrimitive z (a n)) := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_range_sub' a,
        Finset.sum_range_sub' (fun i => shellPrimitive z (a i))]
    _ ≤ w + 2*z := by
      have ht := hp n le_rfl
      have hs := shellPrimitive_le (hp 0 (Nat.zero_le n)) hz
      have hu := shellPrimitive_nonneg ht hz
      rw [ha] at hs ⊢
      linarith only [hs,hu,mul_nonneg ht.le hw]

end JSPPenrose.BrayHalf

