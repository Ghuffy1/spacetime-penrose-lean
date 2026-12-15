module

public import JSPPenrose.AxialHessianCoercivity

/-! Intrinsic tensor contractions are controlled by the actual Hilbert--Schmidt norm. -/

@[expose] public section

namespace JSPPenrose.MetricContraction

noncomputable section

open scoped BigOperators RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem apply_abs_le_sqrt_normSq (tensor : V →L[ℝ] V →L[ℝ] ℝ) (first second : V) :
    |tensor first second| ≤ Real.sqrt (normSq tensor) * ‖first‖ * ‖second‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (normSq_nonneg tensor)]
  exact apply_sq_le_normSq_mul_norm_sq tensor first second

theorem contractions_bound_of_pair_bound
    (tensor : V →L[ℝ] V →L[ℝ] ℝ) (bound : ℝ) (hbound : 0 ≤ bound)
    (hpair : ∀ first second : V, |tensor first second| ≤ bound * ‖first‖ * ‖second‖) :
    |trace tensor| ≤ (Module.finrank ℝ V : ℝ) * bound ∧
      normSq tensor ≤ (Module.finrank ℝ V : ℝ) ^ 2 * bound ^ 2 := by
  classical
  let basis := stdOrthonormalBasis ℝ V
  have hentry (first second) : |tensor (basis first) (basis second)| ≤ bound := by
    simpa only [basis.norm_eq_one, mul_one] using hpair (basis first) (basis second)
  constructor
  · rw [trace_eq_sum tensor basis]
    calc
      _ ≤ ∑ index, |tensor (basis index) (basis index)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _index : Fin (Module.finrank ℝ V), bound :=
        Finset.sum_le_sum (fun index _ => hentry index index)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · rw [normSq_eq_sum tensor basis]
    have hsquare (first second) : (tensor (basis first) (basis second)) ^ 2 ≤ bound ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hbound).mpr (hentry first second)
    calc
      _ ≤ ∑ _first : Fin (Module.finrank ℝ V), ∑ _second : Fin (Module.finrank ℝ V), bound ^ 2 :=
        Finset.sum_le_sum (fun first _ => Finset.sum_le_sum (fun second _ => hsquare first second))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end

end JSPPenrose.MetricContraction
