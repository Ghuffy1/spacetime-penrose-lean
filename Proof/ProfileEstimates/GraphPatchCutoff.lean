module

public import ProfileEstimates.GraphPatchUpper

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Set

def innerPatchLevel (m : ℕ) : ℝ := 1 - (1/2:ℝ)^m / 2

def iterationPatchLevel (m n : ℕ) : ℝ := innerPatchLevel m + (1/2:ℝ)^(m+n)/4

def iterationCutoff (m n : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (16 * (2:ℝ)^(m+n) * (iterationPatchLevel m n - t) - 1)

theorem cutoff_patch_levels (m n : ℕ) : innerPatchLevel m < iterationPatchLevel m n ∧
    iterationPatchLevel m 0 = innerPatchLevel (m+1) ∧ iterationPatchLevel m n < 1 := by
  have h : 0 < (1/2:ℝ)^m := by positivity
  have hn : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  dsimp only [iterationPatchLevel, innerPatchLevel, Nat.add_zero]
  have h' : 0 < (1/2:ℝ)^(m+n) := by positivity
  refine ⟨by linarith only [h'], ?_, ?_⟩
  · rw [pow_succ]; ring
  · rw [pow_add]
    nlinarith only [mul_le_mul_of_nonneg_left hn h.le, h]

theorem iterationCutoff_deriv (m n : ℕ) (t : ℝ) :
    deriv (iterationCutoff m n) t =
      deriv Real.smoothTransition (16 * (2:ℝ)^(m+n) * (iterationPatchLevel m n - t) - 1) *
        (-(16 * (2:ℝ)^(m+n))) := by
  let a := 16 * (2:ℝ)^(m+n)
  let R := iterationPatchLevel m n
  have h := ((((hasDerivAt_id t).const_sub R).const_mul a).sub_const 1)
  have hd := ((Real.smoothTransition.contDiff : ContDiff ℝ 1 _).differentiable (by simp) _).hasDerivAt.comp t h
  change deriv (fun x : ℝ => Real.smoothTransition (a * (R-x) - 1)) t = _
  simpa only [a, R, Function.comp_def, id_eq, mul_neg, mul_one] using hd.deriv

/-- Smooth cutoffs equal one on the next smaller patch. Their values and
derivatives vanish on the complement of the current patch, including the
level set itself. Constants are independent of the two iteration indices. -/
theorem exists_iteration_cutoff_bound : ∃ C ≥ (0 : ℝ), ∀ (m n : ℕ) (t : ℝ),
    iterationCutoff m n t ∈ Icc (0:ℝ) 1 ∧
    (t ≤ iterationPatchLevel m (n+1) → iterationCutoff m n t = 1) ∧
    (iterationPatchLevel m n ≤ t → iterationCutoff m n t = 0 ∧ deriv (iterationCutoff m n) t = 0) ∧
    |deriv (iterationCutoff m n) t| ≤ C * (2:ℝ)^(m+n) := by
  obtain ⟨G, hG, hder⟩ := EllipticPdes.Extension.exists_bound_deriv_smoothTransition
  refine ⟨16*G, by positivity, ?_⟩
  intro m n t
  let a := 16 * (2:ℝ)^(m+n)
  let R := iterationPatchLevel m n
  have ha : 0 < a := by dsimp only [a]; positivity
  have hgap : a * (R - iterationPatchLevel m (n+1)) = 2 := by
    have hcancel : (2:ℝ)^(m+n) * (1/2:ℝ)^(m+n) = 1 := by rw [← mul_pow]; norm_num
    dsimp only [a, R, iterationPatchLevel]
    rw [← Nat.add_assoc, pow_succ]
    linarith only [hcancel]
  refine ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_, ?_⟩
  · intro hin
    apply Real.smoothTransition.one_of_one_le
    change 1 ≤ a * (R-t) - 1
    nlinarith only [hgap, mul_nonneg ha.le (sub_nonneg.mpr hin)]
  · intro hout
    have hn : a * (R-t) - 1 < 0 := by linarith only [mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr hout)]
    refine ⟨Real.smoothTransition.zero_of_nonpos hn.le, ?_⟩
    rw [iterationCutoff_deriv, EllipticPdes.Extension.deriv_smoothTransition_eq_zero
      (show a * (R-t)-1 ∉ Icc (0:ℝ) 1 from fun hh => (not_le_of_gt hn) hh.1), zero_mul]
  · rw [iterationCutoff_deriv, abs_mul, abs_neg, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_right (hder _) ha.le).trans_eq (by dsimp only [a]; ring)

/-- Bound for the squared base covector of the actual composed cutoff. -/
theorem exists_composed_cutoff_cost (T : ℝ) (hT : 0 ≤ T) :
    ∃ J ≥ (0:ℝ), ∀ (m n : ℕ) (t : ℝ) (dφ : CartesianPoint), axialPair 1 dφ dφ ≤ T →
      let η := iterationCutoff m n t
      let dη : CartesianPoint := fun i => deriv (iterationCutoff m n) t * dφ i
      (t < iterationPatchLevel m (n+1) → η = 1) ∧
      (t < iterationPatchLevel m n → η^2 + axialPair 1 dη dη ≤ 1 + J * (4:ℝ)^(m+n)) ∧
      (iterationPatchLevel m n ≤ t → η^2 + axialPair 1 dη dη = 0) := by
  obtain ⟨C, hC, hcut⟩ := exists_iteration_cutoff_bound
  refine ⟨C^2*T, by positivity, ?_⟩
  intro m n t dφ hφ η dη
  obtain ⟨hη, hin, hout, hd⟩ := hcut m n t
  have hid : axialPair 1 dη dη = (deriv (iterationCutoff m n) t)^2 * axialPair 1 dφ dφ := by
    dsimp only [axialPair, dη]; ring
  refine ⟨fun h => hin h.le, ?_, ?_⟩
  · intro _
    have hη₁ : η^2 ≤ 1 := by simpa using pow_le_pow_left₀ hη.1 hη.2 2
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs, mul_pow, ← pow_mul, Nat.mul_comm (m+n) 2, pow_mul, show (2:ℝ)^2 = 4 by norm_num] at hsq
    rw [hid]
    nlinarith only [hη₁, mul_le_mul_of_nonneg_left hφ (sq_nonneg (deriv (iterationCutoff m n) t)),
      mul_le_mul_of_nonneg_right hsq hT]
  · intro h
    obtain ⟨hη0, hd0⟩ := hout h
    rw [hid, hd0, show η = 0 from hη0]
    ring

end JSPPenrose.FixedProfileJet

