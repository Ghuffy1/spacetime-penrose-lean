module

public import JSPPenrose.IntrinsicContractions

/-!
Trace and squared Hilbert-Schmidt norm of a constant affine combination of
a covariant two-tensor and the inner product.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.MetricContraction

noncomputable section

open scoped BigOperators

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

def metricInnerForm : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (innerₗ V) 1 (fun first second => by
    change ‖inner ℝ first second‖ ≤ 1 * ‖first‖ * ‖second‖
    simpa only [one_mul] using norm_inner_le_norm first second)

@[simp] theorem metricInnerForm_apply (first second : V) :
    metricInnerForm first second = inner ℝ first second := rfl

theorem metricInnerForm_eq_innerSL :
    (metricInnerForm : V →L[ℝ] V →L[ℝ] ℝ) = (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) := by
  ext first second
  rfl

theorem trace_innerSL : trace (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) =
    (Module.finrank ℝ V : ℝ) := by
  calc
    trace (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) =
        ∑ _i : Fin (Module.finrank ℝ V), (1 : ℝ) := by
      rw [trace_eq_sum _ (stdOrthonormalBasis ℝ V)]
      apply Finset.sum_congr rfl
      intro i _
      change inner ℝ ((stdOrthonormalBasis ℝ V) i) ((stdOrthonormalBasis ℝ V) i) = 1
      exact (stdOrthonormalBasis ℝ V).inner_eq_one i
    _ = (Module.finrank ℝ V : ℝ) := by simp

theorem trace_affine_inner (tensor : V →L[ℝ] V →L[ℝ] ℝ) (a b : ℝ) :
    trace (a • tensor + b • (metricInnerForm : V →L[ℝ] V →L[ℝ] ℝ)) =
      a * trace tensor + b * (Module.finrank ℝ V : ℝ) := by
  rw [trace_add, trace_smul, trace_smul, metricInnerForm_eq_innerSL, trace_innerSL]
  simp only [smul_eq_mul]

theorem normSq_affine_inner (tensor : V →L[ℝ] V →L[ℝ] ℝ) (a b : ℝ) :
    normSq (a • tensor + b • (metricInnerForm : V →L[ℝ] V →L[ℝ] ℝ)) =
      a ^ 2 * normSq tensor + 2 * a * b * trace tensor +
        b ^ 2 * (Module.finrank ℝ V : ℝ) := by
  classical
  let basis := stdOrthonormalBasis ℝ V
  have hentry (i j : Fin (Module.finrank ℝ V)) :
      (a • tensor + b • (metricInnerForm : V →L[ℝ] V →L[ℝ] ℝ)) (basis i) (basis j) =
        a * tensor (basis i) (basis j) + if i = j then b else 0 := by
    simp only [add_apply, smul_apply, smul_eq_mul, metricInnerForm_apply,
      basis.inner_eq_ite]
    split_ifs <;> ring
  have hrow (i : Fin (Module.finrank ℝ V)) :
      (∑ j, ((a • tensor + b • (metricInnerForm : V →L[ℝ] V →L[ℝ] ℝ)) (basis i) (basis j)) ^ 2) =
        a ^ 2 * (∑ j, (tensor (basis i) (basis j)) ^ 2) +
          2 * a * b * tensor (basis i) (basis i) + b ^ 2 := by
    calc
      _ = ∑ j, (a ^ 2 * (tensor (basis i) (basis j)) ^ 2 +
          if i = j then 2 * a * b * tensor (basis i) (basis i) + b ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hentry]
        by_cases hij : i = j
        · subst j
          simp only [ite_true]
          ring
        · simp only [hij, ite_false, add_zero]
          ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [add_assoc]
  calc
    normSq (a • tensor + b • (metricInnerForm : V →L[ℝ] V →L[ℝ] ℝ)) =
        ∑ i, (a ^ 2 * (∑ j, (tensor (basis i) (basis j)) ^ 2) +
          2 * a * b * tensor (basis i) (basis i) + b ^ 2) := by
      rw [normSq_eq_sum _ basis]
      exact Finset.sum_congr rfl fun i _ => hrow i
    _ = a ^ 2 * (∑ i, ∑ j, (tensor (basis i) (basis j)) ^ 2) +
        2 * a * b * (∑ i, tensor (basis i) (basis i)) +
          b ^ 2 * (Module.finrank ℝ V : ℝ) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ = _ := by
      rw [← normSq_eq_sum tensor basis, ← trace_eq_sum tensor basis]

end

end JSPPenrose.MetricContraction
