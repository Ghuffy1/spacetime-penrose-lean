module

public import JSPPenrose.DerivativeDecay

/-!
Leibniz bounds for differentiated decay on the coordinate end. Local
smoothness is retained in the hypotheses so the differentiated products
are the actual derivatives at every sufficiently distant point.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Topology Manifold Matrix.Norms.Elementwise

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_iteratedFDeriv_smul_le_at {function : SpatialPoint → ℝ} {field : SpatialPoint → F}
    {point : SpatialPoint} {order : ℕ}
    (hfunction : ContDiffAt ℝ order function point) (hfield : ContDiffAt ℝ order field point) :
    ‖iteratedFDeriv ℝ order (fun x => function x • field x) point‖ ≤
      ∑ i ∈ Finset.range (order + 1), (order.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i function point‖ * ‖iteratedFDeriv ℝ (order - i) field point‖ := by
  obtain ⟨firstSet, hfirstSet, hfirstSmooth⟩ := hfunction.contDiffOn le_rfl (by simp)
  obtain ⟨secondSet, hsecondSet, hsecondSmooth⟩ := hfield.contDiffOn le_rfl (by simp)
  let neighborhood := interior firstSet ∩ interior secondSet
  have hopen : IsOpen neighborhood := isOpen_interior.inter isOpen_interior
  have hpoint : point ∈ neighborhood :=
    ⟨mem_interior_iff_mem_nhds.mpr hfirstSet, mem_interior_iff_mem_nhds.mpr hsecondSet⟩
  have hfirst : ContDiffOn ℝ order function neighborhood :=
    hfirstSmooth.mono (inter_subset_left.trans interior_subset)
  have hsecond : ContDiffOn ℝ order field neighborhood :=
    hsecondSmooth.mono (inter_subset_right.trans interior_subset)
  have hbound := norm_iteratedFDerivWithin_smul_le hfirst hsecond hopen.uniqueDiffOn hpoint
    (le_refl (order : ℕ∞ω))
  have hfunctionDerivative (i : ℕ) :
      iteratedFDerivWithin ℝ i function neighborhood point = iteratedFDeriv ℝ i function point :=
    iteratedFDerivWithin_of_isOpen i hopen hpoint
  have hfieldDerivative (i : ℕ) :
      iteratedFDerivWithin ℝ i field neighborhood point = iteratedFDeriv ℝ i field point :=
    iteratedFDerivWithin_of_isOpen i hopen hpoint
  have hproductDerivative :
      iteratedFDerivWithin ℝ order (fun x => function x • field x) neighborhood point =
        iteratedFDeriv ℝ order (fun x => function x • field x) point :=
    iteratedFDerivWithin_of_isOpen order hopen hpoint
  simpa only [hfunctionDerivative, hfieldDerivative, hproductDerivative] using hbound

theorem DerivativeDecay.smul {function : SpatialPoint → ℝ} {field : SpatialPoint → F}
    {order : ℕ} {firstRate secondRate : ℝ}
    (hfunction : DerivativeDecay order firstRate function)
    (hfield : DerivativeDecay order secondRate field) (smoothRadius : ℝ)
    (hfunctionSmooth : ∀ point : SpatialPoint, smoothRadius < ‖point‖ → ContDiffAt ℝ order function point)
    (hfieldSmooth : ∀ point : SpatialPoint, smoothRadius < ‖point‖ → ContDiffAt ℝ order field point) :
    DerivativeDecay order (firstRate + secondRate) (fun x => function x • field x) := by
  obtain ⟨firstConstant, hfirstConstant, firstRadius, hfirstRadius, hfirstBound⟩ := hfunction
  obtain ⟨secondConstant, hsecondConstant, secondRadius, _, hsecondBound⟩ := hfield
  refine ⟨(2 : ℝ) ^ order * (firstConstant * secondConstant), by positivity,
    max firstRadius (max secondRadius (max smoothRadius 1)),
    hfirstRadius.trans_le (le_max_left _ _), ?_⟩
  intro n hn point hpoint
  have hfirstPoint := (le_max_left _ _).trans_lt hpoint
  have hsecondPoint := (le_max_left secondRadius (max smoothRadius 1)).trans_lt
    ((le_max_right _ _).trans_lt hpoint)
  have hinnerPoint := (le_max_right secondRadius (max smoothRadius 1)).trans_lt
    ((le_max_right _ _).trans_lt hpoint)
  have hsmoothPoint := (le_max_left smoothRadius 1).trans_lt hinnerPoint
  have hnormPositive : 0 < ‖point‖ := lt_trans zero_lt_one ((le_max_right smoothRadius 1).trans_lt hinnerPoint)
  have hproduct (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      ‖iteratedFDeriv ℝ i function point‖ * ‖iteratedFDeriv ℝ (n - i) field point‖ ≤
        firstConstant * secondConstant * ‖point‖ ^ (-(firstRate + secondRate + (n : ℝ))) := by
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpowers : ‖point‖ ^ (-(firstRate + (i : ℝ))) *
        ‖point‖ ^ (-(secondRate + ((n - i : ℕ) : ℝ))) =
        ‖point‖ ^ (-(firstRate + secondRate + (n : ℝ))) := by
      rw [← Real.rpow_add hnormPositive, Nat.cast_sub hin]
      congr 1
      ring
    calc
      _ ≤ (firstConstant * ‖point‖ ^ (-(firstRate + (i : ℝ)))) *
          (secondConstant * ‖point‖ ^ (-(secondRate + ((n - i : ℕ) : ℝ)))) :=
        mul_le_mul (hfirstBound i (hin.trans hn) point hfirstPoint)
          (hsecondBound (n - i) ((Nat.sub_le n i).trans hn) point hsecondPoint)
          (norm_nonneg _) (mul_nonneg hfirstConstant.le (Real.rpow_nonneg (norm_nonneg _) _))
      _ = _ := by
        calc
          _ = firstConstant * secondConstant *
              (‖point‖ ^ (-(firstRate + (i : ℝ))) *
                ‖point‖ ^ (-(secondRate + ((n - i : ℕ) : ℝ)))) := by ring
          _ = _ := by rw [hpowers]
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i function point‖ * ‖iteratedFDeriv ℝ (n - i) field point‖ :=
      norm_iteratedFDeriv_smul_le_at
        ((hfunctionSmooth point hsmoothPoint).of_le (by exact_mod_cast hn))
        ((hfieldSmooth point hsmoothPoint).of_le (by exact_mod_cast hn))
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (firstConstant * secondConstant * ‖point‖ ^ (-(firstRate + secondRate + (n : ℝ)))) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hproduct i hi) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ n *
        (firstConstant * secondConstant * ‖point‖ ^ (-(firstRate + secondRate + (n : ℝ)))) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose n
    _ ≤ (2 : ℝ) ^ order * (firstConstant * secondConstant) *
        ‖point‖ ^ (-(firstRate + secondRate + (n : ℝ))) := by
      calc
        _ ≤ (2 : ℝ) ^ order * (firstConstant * secondConstant *
            ‖point‖ ^ (-(firstRate + secondRate + (n : ℝ)))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)
            (mul_nonneg (mul_nonneg hfirstConstant.le hsecondConstant.le)
              (Real.rpow_nonneg (norm_nonneg point) _))
        _ = _ := by ring

theorem DerivativeDecay.mul {first second : SpatialPoint → ℝ} {order : ℕ} {firstRate secondRate : ℝ}
    (hfirst : DerivativeDecay order firstRate first) (hsecond : DerivativeDecay order secondRate second)
    (smoothRadius : ℝ)
    (hfirstSmooth : ∀ point : SpatialPoint, smoothRadius < ‖point‖ → ContDiffAt ℝ order first point)
    (hsecondSmooth : ∀ point : SpatialPoint, smoothRadius < ‖point‖ → ContDiffAt ℝ order second point) :
    DerivativeDecay order (firstRate + secondRate) (fun x => first x * second x) := by
  simpa only [smul_eq_mul] using hfirst.smul hsecond smoothRadius hfirstSmooth hsecondSmooth

end

end JSPPenrose
