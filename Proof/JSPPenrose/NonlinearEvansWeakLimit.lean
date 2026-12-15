module

public import JSPPenrose.NonlinearEvansEnergy
public import EllipticPdes.Regularity.CutoffDeriv

/-!
A nonlinear Evans energy bound gives an actual H01 weak derivative
by weak compactness. The weak-limit argument reuses the attributed
EllipticPdes difference-quotient and closed-subspace machinery.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity

variable {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}

theorem cutoff_difference_graph_norm_bound
    {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hregion : MeasurableSet region) (hcutoff : IsTestFn region cutoff)
    (function : H01 region) (direction : Fin dimension) (step bound : ℝ)
    (henergy : (∑ index : Fin dimension, ‖mulTest hcutoff
      (diffQuotD direction step hregion ((function : H1amb region) index.succ))‖ ^ 2) ≤ bound) :
    ‖cutoffMul hcutoff (diffQuotG direction step hregion (function : H1amb region))‖ ≤
      Real.sqrt ((hcutoff.supNorm * ‖(function : H1amb region) direction.succ‖) ^ 2 +
        2 * bound + 2 * ∑ index, (hcutoff.partialSupNorm index *
          ‖(function : H1amb region) direction.succ‖) ^ 2) := by
  let derivativeNorm := ‖(function : H1amb region) direction.succ‖
  have hvalue : ‖diffQuotD direction step hregion ((function : H1amb region) 0)‖ ≤ derivativeNorm :=
    norm_diffQuotD_le_grad hregion direction function step
  have hzero : ‖cutoffMul hcutoff (diffQuotG direction step hregion (function : H1amb region)) 0‖ ≤
      hcutoff.supNorm * derivativeNorm := by
    rw [cutoffMulOn_apply_zero, diffQuotG_apply]
    exact (norm_mulTest_le_supNorm _ _).trans
      (mul_le_mul_of_nonneg_left hvalue hcutoff.supNorm_nonneg)
  have hsuccessor (index : Fin dimension) :
      ‖cutoffMul hcutoff (diffQuotG direction step hregion (function : H1amb region)) index.succ‖ ^ 2 ≤
        2 * ‖mulTest hcutoff
          (diffQuotD direction step hregion ((function : H1amb region) index.succ))‖ ^ 2 +
        2 * (hcutoff.partialSupNorm index * derivativeNorm) ^ 2 := by
    rw [cutoffMulOn_apply_succ, diffQuotG_apply, diffQuotG_apply]
    have hpartial := (norm_mulTestPartial_le_supNorm hcutoff index
      (diffQuotD direction step hregion ((function : H1amb region) 0))).trans
        (mul_le_mul_of_nonneg_left hvalue (hcutoff.partialSupNorm_nonneg index))
    have hsum := (norm_add_le
      (mulTest hcutoff
        (diffQuotD direction step hregion ((function : H1amb region) index.succ)))
      (mulTestPartial hcutoff index
        (diffQuotD direction step hregion ((function : H1amb region) 0)))).trans
      (add_le_add le_rfl hpartial)
    have hsquare := pow_le_pow_left₀ (norm_nonneg _) hsum 2
    nlinarith only [hsquare, sq_nonneg (‖mulTest hcutoff
      (diffQuotD direction step hregion ((function : H1amb region) index.succ))‖ -
        hcutoff.partialSupNorm index * derivativeNorm)]
  have hsum := Finset.sum_le_sum (fun index (_ : index ∈ Finset.univ) => hsuccessor index)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hweighted := mul_le_mul_of_nonneg_left henergy (by norm_num : (0 : ℝ) ≤ 2)
  have hzeroSquare := pow_le_pow_left₀ (norm_nonneg _) hzero 2
  apply Real.le_sqrt_of_sq_le
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  dsimp only [derivativeNorm] at hzeroSquare hsum
  linarith

theorem exists_cutoff_weak_derivative
    {cutoff : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hregion : MeasurableSet region) (hcutoff : IsTestFn region cutoff)
    (function : H01 region) (direction : Fin dimension)
    (margin : ℝ) (hmargin : 0 < margin) (bound : ℝ)
    (hshiftInside : ∀ step : ℝ, |step| < margin →
      ∀ point ∈ tsupport cutoff, point + hshift direction step ∈ region)
    (henergy : ∀ step : ℝ, step ≠ 0 → |step| < margin →
      (∑ index : Fin dimension, ‖mulTest hcutoff
        (diffQuotD direction step hregion ((function : H1amb region) index.succ))‖ ^ 2) ≤ bound) :
    ∃ derivative : H1amb region, derivative ∈ H01 region ∧
      derivative 0 = mulTest hcutoff ((function : H1amb region) direction.succ) ∧
      ∀ index, HasWeakDeriv index
        (extendL2 hregion (mulTest hcutoff ((function : H1amb region) direction.succ)))
        (extendL2 hregion (derivative index.succ)) := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨steps, _, hsteps, hstepsLimit⟩ := exists_seq_strictAnti_tendsto' hmargin
  have hsmall (number : ℕ) : |steps number| < margin := by
    rw [abs_of_pos (hsteps number).1]
    exact (hsteps number).2
  let approximations : ℕ → H1amb region := fun number =>
    cutoffMul hcutoff (diffQuotG direction (steps number) hregion (function : H1amb region))
  have hmember (number : ℕ) : approximations number ∈ H01 region :=
    cutoffMul_diffQuotG_mem_H01 hcutoff direction hregion
      (hshiftInside (steps number) (hsmall number)) function.property
  have hbound (number : ℕ) : ‖approximations number‖ ≤
      Real.sqrt ((hcutoff.supNorm * ‖(function : H1amb region) direction.succ‖) ^ 2 +
        2 * bound + 2 * ∑ index, (hcutoff.partialSupNorm index *
          ‖(function : H1amb region) direction.succ‖) ^ 2) :=
    cutoff_difference_graph_norm_bound hregion hcutoff function direction (steps number) bound
      (henergy (steps number) (hsteps number).1.ne' (hsmall number))
  obtain ⟨derivative, subsequence, hsubsequence, _, hweak⟩ :=
    exists_weak_limit_of_bounded_hilbert hbound
  have hderivativeMember : derivative ∈ H01 region :=
    mem_of_tendsto_inner_of_mem (H01 region) (fun number => hmember (subsequence number)) hweak
  have hvalue : derivative 0 = mulTest hcutoff ((function : H1amb region) direction.succ) := by
    apply ext_inner_left ℝ
    intro test
    have hsingle (graph : H1amb region) :
        inner ℝ graph (PiLp.single 2 (0 : Fin (dimension + 1)) test) = inner ℝ test (graph 0) := by
      rw [real_inner_comm, inner_single_left]
    have hweakValue : Tendsto (fun number => inner ℝ test (approximations (subsequence number) 0))
        atTop (𝓝 (inner ℝ test (derivative 0))) := by
      have h := hweak (PiLp.single 2 (0 : Fin (dimension + 1)) test)
      simpa only [hsingle] using h
    have hderivative := tendsto_inner_diffQuot_of_hasWeakDeriv direction
      (hasWeakDeriv_extendL2_of_mem_H01 hregion direction function.property)
      (fun number => (hsteps (subsequence number)).1.ne')
      (hstepsLimit.comp hsubsequence.tendsto_atTop)
      (extendL2 hregion (mulTest hcutoff test))
    have hlimitValue : Tendsto
        (fun number => inner ℝ test (approximations (subsequence number) 0)) atTop
        (𝓝 (inner ℝ test (mulTest hcutoff ((function : H1amb region) direction.succ)))) := by
      have hright : inner ℝ (extendL2 hregion ((function : H1amb region) direction.succ))
          (extendL2 hregion (mulTest hcutoff test)) =
          inner ℝ test (mulTest hcutoff ((function : H1amb region) direction.succ)) := by
        rw [(extendL2 hregion).inner_map_map, real_inner_comm,
          ← inner_mulTest_comm hcutoff test ((function : H1amb region) direction.succ)]
      rw [hright] at hderivative
      have hpair (number : ℕ) : inner ℝ test (approximations (subsequence number) 0) =
          inner ℝ (diffQuot direction (steps (subsequence number))
            (extendL2 hregion ((function : H1amb region) 0)))
            (extendL2 hregion (mulTest hcutoff test)) := by
        dsimp only [approximations]
        rw [cutoffMulOn_apply_zero, diffQuotG_apply,
          ← inner_mulTest_comm hcutoff test _, ← restrictL2_diffQuot_extendL2,
          ← extendL2_inner_restrictL2]
        exact real_inner_comm _ _
      exact hderivative.congr (fun number => (hpair number).symm)
    exact tendsto_nhds_unique hweakValue hlimitValue
  refine ⟨derivative, hderivativeMember, hvalue, ?_⟩
  intro index
  rw [← hvalue]
  exact hasWeakDeriv_extendL2_of_mem_H01 hregion index hderivativeMember

end

end JSPPenrose.NonlinearEvans
