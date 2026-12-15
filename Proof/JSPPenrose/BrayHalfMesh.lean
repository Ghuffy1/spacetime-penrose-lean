import JSPPenrose.BrayHalfPath

/-! Constant decrements of the asymptotic conformal scale. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000

namespace Diffuse

def mesh (a : ℝ) (n : ℕ) : ℝ := (1-a) / (n:ℝ)
def scaleAt (a : ℝ) (n i : ℕ) : ℝ := 1 - (i:ℝ) * mesh a n

variable {a E : ℝ} {n i : ℕ} {B C : ℕ → ℝ}

theorem scaleAt_zero (a : ℝ) (n : ℕ) : scaleAt a n 0 = 1 := by simp [scaleAt]

theorem mesh_pos (ha : a < 1) (hn : 0 < n) : 0 < mesh a n :=
  div_pos (sub_pos.mpr ha) (Nat.cast_pos.mpr hn)

theorem scaleAt_last (a : ℝ) (hn : 0 < n) : scaleAt a n n = a := by
  rw [scaleAt,mesh,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  ring

theorem scaleAt_succ (a : ℝ) (n i : ℕ) :
    scaleAt a n (i+1) = scaleAt a n i - mesh a n := by
  rw [scaleAt,scaleAt,Nat.cast_add,Nat.cast_one]
  ring

theorem scaleAt_diff (a : ℝ) (n i : ℕ) :
    scaleAt a n i - scaleAt a n (i+1) = mesh a n := by
  rw [scaleAt_succ,sub_sub_cancel]

theorem scaleAt_mem (ha : a < 1) (hn : 0 < n) (hi : i ≤ n) :
    scaleAt a n i ∈ Icc a 1 := by
  have hp := mesh_pos ha hn
  constructor
  · have hu := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hp.le
    have he := scaleAt_last a hn
    unfold scaleAt at *
    linarith only [hu,he]
  exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hp.le)

theorem last_coefficient
    (h : DiscreteCharges E n (scaleAt a n) B C)
    (hl : capacity (scaleAt a n n) (B n) (C n) ≤ mass E (scaleAt a n n) (B n))
    (hn : 0 < n) : C n ≤ E/2 + E/2 / a^2 := by
  have hp := h.pos n le_rfl
  have hu := (h.bounds n le_rfl).2
  rw [scaleAt_last a hn] at hp hl hu
  unfold capacity at hl
  unfold mass at hu hl
  rw [← sub_le_iff_le_add', le_div_iff₀ (sq_pos_of_pos hp)]
  linarith only [hu,hl]

/-- For fixed final scale, the accumulated area error tends to zero by choosing
the Young parameter small and then taking a fine mesh. -/
theorem small_error {δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (B Q : ℝ) :
    ∃ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      (4*mesh a n/a^4) * ((n:ℝ)*(ε*(2*B+1)) + ε⁻¹ * Q) < δ := by
  have he : Tendsto (fun ε : ℝ => (4*(1-a)/a^4)*(ε*(2*B+1))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hx : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul,mul_zero] using (hx.mul_const (2*B+1)).const_mul (4*(1-a)/a^4)
  obtain ⟨ε,hε,hε'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (he.eventually (gt_mem_nhds hδ))).exists
  let L := (4*(1-a)/a^4)*(ε*(2*B+1))
  let K := (4*(1-a)/a^4)*(ε⁻¹ * Q)
  have hlim : Tendsto (fun n : ℕ => L + K/(n:ℝ)) atTop (𝓝 L) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=L)).add
      (tendsto_const_nhds (x:=K) |>.div_atTop tendsto_natCast_atTop_atTop)
  refine ⟨ε,hε,?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds hε'),eventually_gt_atTop 0] with n h hn
  have hn' : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  apply lt_of_eq_of_lt _ h
  unfold mesh L K
  field_simp
end Diffuse

end JSPPenrose.BrayHalf

