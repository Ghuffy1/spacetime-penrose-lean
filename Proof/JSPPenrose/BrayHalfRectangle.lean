import JSPPenrose.BrayHalfSurfacePrimitive

/-! A discrete circulation argument for a separator of a rectangle. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Rectangle

open Set Filter Metric
open scoped Topology
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false


abbrev Plane := ℝ × ℝ

def Good (f g : Plane → ℝ) (V : Set Plane) : Prop :=
  (∀ p ∈ V, ∀ q ∈ V, f p = f q) ∨
  ((∀ p ∈ V, ∀ q ∈ V, g p = g q) ∧ (∀ p ∈ V, p.1 = 0 → g p = 1) ∧
    (∀ p ∈ V, p.1 = 1 → g p = 0))

def edge (f g : Plane → ℝ) (a b : Plane) : ℝ := g a * (f b - f a)

variable {f g : Plane → ℝ} {V : Set Plane} {a b c d : Plane}

theorem Good.loop (h : Good f g V) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V) :
    edge f g b d - edge f g a c = edge f g c d - edge f g a b := by
  unfold edge
  rcases h with h|⟨h,_,_⟩
  · rw [h d hd a ha,h b hb a ha,h c hc a ha]
    ring
  rw [h b hb a ha,h c hc a ha]
  ring

theorem Good.left (h : Good f g V) (ha : a ∈ V) (hb : b ∈ V) (hz : a.1 = 0) :
    edge f g a b = f b - f a := by
  unfold edge
  rcases h with h|⟨_,h,_⟩
  · rw [h b hb a ha,sub_self,mul_zero]
  rw [h _ ha hz,one_mul]

theorem Good.right (h : Good f g V) (ha : a ∈ V) (hb : b ∈ V) (hz : a.1 = 1) :
    edge f g a b = 0 := by
  unfold edge
  rcases h with h|⟨_,_,h⟩
  · rw [h b hb a ha,sub_self,mul_zero]
  rw [h _ ha hz,zero_mul]

theorem discrete (P : ℕ → ℕ → Plane) {n : ℕ} (hn : 0 < n)
    (h₀ : ∀ i ≤ n, f (P i 0) = 1) (h₁ : ∀ i ≤ n, f (P i n) = 0)
    (hl : ∀ j ≤ n, (P 0 j).1 = 0) (hr : ∀ j ≤ n, (P n j).1 = 1)
    (h : ∀ i ≤ n, ∀ j < n, ∃ U, Good f g U ∧ P i j ∈ U ∧ P (i+1) j ∈ U ∧
      P i (j+1) ∈ U ∧ P (i+1) (j+1) ∈ U) : False := by
  let hor (i j : ℕ) := edge f g (P i j) (P (i+1) j)
  let vert (i j : ℕ) := edge f g (P i j) (P i (j+1))
  let J (i : ℕ) := ∑ j ∈ Finset.range n, vert i j
  have hd (i : ℕ) (hi : i < n) : J (i+1) - J i = 0 := by
    have he (j) (hj : j ∈ Finset.range n) :
        vert (i+1) j - vert i j = hor i (j+1) - hor i j := by
      obtain ⟨U,hu,ha,hb,hc,hd⟩ := h i hi.le j (Finset.mem_range.mp hj)
      exact hu.loop ha hb hc hd
    unfold J
    rw [← Finset.sum_sub_distrib,Finset.sum_congr rfl he,Finset.sum_range_sub]
    unfold hor edge
    rw [h₁ _ hi,h₁ _ hi.le,h₀ _ hi,h₀ _ hi.le]
    ring
  have he : J n - J 0 = 0 := by
    rw [← Finset.sum_range_sub]
    exact Finset.sum_eq_zero fun i hi => hd i (Finset.mem_range.mp hi)
  have hj₀ : J 0 = -1 := by
    have hu (j) (hj : j ∈ Finset.range n) : vert 0 j = f (P 0 (j+1)) - f (P 0 j) := by
      have hj' := Finset.mem_range.mp hj
      obtain ⟨U,hU,ha,_,hb,_⟩ := h 0 hn.le j hj'
      exact hU.left ha hb (hl j hj'.le)
    unfold J
    rw [Finset.sum_congr rfl hu,Finset.sum_range_sub (fun j => f (P 0 j)),
      h₁ _ hn.le,h₀ _ hn.le,zero_sub]
  have hj₁ : J n = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    obtain ⟨U,hU,ha,_,hb,_⟩ := h n le_rfl j hj'
    exact hU.right ha hb (hr j hj'.le)
  linarith

end JSPPenrose.BrayHalf.Rectangle
