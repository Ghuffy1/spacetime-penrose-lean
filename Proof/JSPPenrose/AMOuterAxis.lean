import JSPPenrose.AMOuterOnGraph

/-! One of six axis rotations is uniformly transverse at every sufficiently steep point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Sheets

abbrev Axis := I × Bool

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_square (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> norm_num [sign]

theorem sign_abs (b : Bool) : |sign b| = 1 := by
  cases b <;> norm_num [sign]

def rows (e : I) : V₂ := fun i => if i = e then 0 else eye i

theorem rows_swap (e i j : I) : rows e i j = if j = e then 0 else eye i j := by
  by_cases hi : i = e
  · subst i; by_cases hj : j = e
    · subst j; simp [rows]
    · simp [rows,eye,hj,Ne.symm hj]
  · by_cases hj : j = e
    · subst j; simp [rows,eye,hi]
    · simp [rows,hi,hj]

theorem pair_eye (e : I) (v : V₁) : d₁ (eye e) v = v e := by simp [d₁,eye]

def rotate (a : Axis) : Plane where
  U := rows a.1
  n := sign a.2 • eye a.1
  v := eye a.1
  a := 0
  basis i j := by
    by_cases hi : i = a.1
    · subst i; simp [rows,d₁,eye]
    by_cases hj : j = a.1
    · subst j; simp [rows,hi,d₁,eye,eq_comm]
    simp [rows,hi,hj,pair_eye,eye,Ne.symm hi,eq_comm]
  perp i := by
    by_cases hi : i = a.1
    · subst i; simp [rows,d₁]
    simp [rows,hi,pair_eye,eye,eq_comm]
  unit := by
    rw [d₁_smul_left,d₁_smul_right,pair_eye]
    simp [eye,← sq,sign_square]
  dual k l := by
    simp only [rows_swap,Pi.smul_apply,smul_eq_mul]
    by_cases hk : k = a.1
    · subst k; simp [eye,← sq,sign_square]
    by_cases hl : l = a.1
    · subst l; simp [eye,hk,Ne.symm hk]
    simp [eye,hk,hl,Ne.symm hk,eq_comm]
  mix k := by
    simp [eye,rows]
  vert := by rw [pair_eye]; simp [eye]

def Transverse (a : Axis) (v : V₁) : Prop :=
  0 < sign a.2 * v a.1 ∧ Wsq eye v ≤ 8 * (sign a.2 * v a.1)^2

theorem transverse_exists (v : V₁) (h : 1 ≤ d₁ v v) : ∃ a, Transverse a v := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image Finset.univ (fun i : I => v i ^ 2)
    Finset.univ_nonempty
  have hl : d₁ v v ≤ 3 * v i ^ 2 := by
    have hm := Finset.sum_le_sum (s:=Finset.univ) (fun j hj => hmax j hj)
    simpa only [d₁,← sq,Finset.sum_const,Finset.card_univ,I,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat] using hm
  obtain ⟨b,hb⟩ : ∃ b, 0 < sign b * v i := by
    rcases lt_or_ge 0 (v i) with hh|hh
    · exact ⟨true,by simpa [sign] using hh⟩
    · have hn : v i ≠ 0 := fun h' => by rw [h'] at hl; norm_num at hl; linarith
      exact ⟨false,by simpa [sign] using lt_of_le_of_ne hh hn⟩
  refine ⟨(i,b),hb,?_⟩
  change Wsq eye v ≤ 8 * (sign b * v i)^2
  rw [Wsq,bil_eye,mul_pow,sign_square,one_mul]
  linarith

theorem transverse_subsequence {v : ℕ → V₁} (h : ∀ᶠ n in atTop, 1 ≤ d₁ (v n) (v n)) :
    ∃ a : Axis, ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ n, Transverse a (v (u n)) := by
  obtain ⟨a,ha⟩ := frequently_exists.mp (h.mono fun n hn => transverse_exists (v n) hn).frequently
  exact ⟨a,extraction_of_frequently_atTop ha⟩

end Sheets

end JSPPenrose.AMOuter.Curvature
