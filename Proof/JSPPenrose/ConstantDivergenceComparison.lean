module

public import JSPPenrose.ConstantDirichletComparison
public import EllipticPdes.Sobolev.GraphEuclidean

/-!
A constant uniformly elliptic Dirichlet problem with L2 divergence
forcing has an actual H01 solution. Its gradient energy is controlled
by the forcing energy with no classical regularity premise.
-/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

def divergenceFunctional {dimension : ℕ}
    (region : Set (EuclideanSpace ℝ (Fin dimension)))
    (forcing : Fin dimension → L2D region) : H01 region →L[ℝ] ℝ :=
  ∑ index, (innerSL ℝ (forcing index)).comp (coordL region index.succ)

theorem divergenceFunctional_apply {dimension : ℕ}
    (region : Set (EuclideanSpace ℝ (Fin dimension)))
    (forcing : Fin dimension → L2D region) (test : H01 region) :
    divergenceFunctional region forcing test =
      ∑ index, inner ℝ (forcing index) ((test : H1amb region) index.succ) := by
  simp only [divergenceFunctional, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, coordL_apply, innerSL_apply_apply]

theorem exists_constant_divergence_comparison
    (matrix : CovariantTensor) (ellipticity matrixBound : ℝ)
    (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound)
    (hbound : ∀ row column, |matrix row column| ≤ matrixBound)
    (hcoercive : ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (Elliptic.matrixCLM matrix vector) vector)
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (forcing : SpatialIndex → L2D (ball center radius)) :
    ∃ correction : H01 (ball center radius),
      (∀ test : H01 (ball center radius),
        (constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive).toEllipticCoeff.bilin (ball center radius) correction test =
            ∑ index, inner ℝ (forcing index) ((test : H1amb (ball center radius)) index.succ)) ∧
      (∑ index : SpatialIndex, ‖(correction : H1amb (ball center radius)) index.succ‖ ^ 2) ≤
        ellipticity⁻¹ ^ 2 * ∑ index : SpatialIndex, ‖forcing index‖ ^ 2 := by
  let region := ball center radius
  let operator := constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive
  let poincareConstant := 2 * radius ^ 2 / 3
  have hpoincare : HasTestPoincare region poincareConstant := by
    intro test htest
    exact ball_poincare center hradius ⟨htest.testGraph, testGraph_mem_H01 htest⟩
  have hform : IsCoercive (operator.toEllipticCoeff.bilin region) :=
    operator.toEllipticCoeff.bilin_coercive region poincareConstant (by positivity) hpoincare
  obtain ⟨correction, hequation, _hunique⟩ :=
    EllipticPdes.lax_milgram hform (divergenceFunctional region forcing)
  have hequation' (test : H01 region) : operator.toEllipticCoeff.bilin region correction test =
      ∑ index, inner ℝ (forcing index) ((test : H1amb region) index.succ) := by
    rw [hequation test, divergenceFunctional_apply]
  let gradientTuple : PiLp 2 (fun _ : SpatialIndex => L2D region) :=
    WithLp.toLp 2 (fun index => (correction : H1amb region) index.succ)
  let forcingTuple : PiLp 2 (fun _ : SpatialIndex => L2D region) := WithLp.toLp 2 forcing
  have hgradientNorm : ‖gradientTuple‖ ^ 2 =
      ∑ index : SpatialIndex, ‖(correction : H1amb region) index.succ‖ ^ 2 := by
    simp only [gradientTuple, PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply]
  have hforcingNorm : ‖forcingTuple‖ ^ 2 = ∑ index : SpatialIndex, ‖forcing index‖ ^ 2 := by
    simp only [forcingTuple, PiLp.norm_sq_eq_of_L2, PiLp.toLp_apply]
  have henergy : ellipticity * ‖gradientTuple‖ ^ 2 ≤ ‖forcingTuple‖ * ‖gradientTuple‖ := by
    calc
      _ ≤ operator.toEllipticCoeff.bilin region correction correction := by
        rw [hgradientNorm]
        exact operator.toEllipticCoeff.bilin_self_ge correction
      _ = inner ℝ forcingTuple gradientTuple := by
        rw [hequation']
        simp only [forcingTuple, gradientTuple, PiLp.inner_apply, PiLp.toLp_apply]
      _ ≤ ‖forcingTuple‖ * ‖gradientTuple‖ := real_inner_le_norm _ _
  have hnormBound : ‖gradientTuple‖ ≤ ellipticity⁻¹ * ‖forcingTuple‖ := by
    by_cases hzero : ‖gradientTuple‖ = 0
    · rw [hzero]
      positivity
    have hpositive : 0 < ‖gradientTuple‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hcancel : ellipticity * ‖gradientTuple‖ ≤ ‖forcingTuple‖ :=
      (mul_le_mul_iff_left₀ hpositive).mp (by simpa only [pow_two, mul_assoc] using henergy)
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ hellipticity).mpr (by simpa only [mul_comm] using hcancel)
  refine ⟨correction, hequation', ?_⟩
  rw [← hgradientNorm, ← hforcingNorm, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnormBound

end

end JSPPenrose.CompactFlatHessian
