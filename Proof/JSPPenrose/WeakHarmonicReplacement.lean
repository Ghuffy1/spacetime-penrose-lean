module

public import JSPPenrose.ConstantDivergenceComparison

/-!
Subtracting the actual constant-coefficient H01 correction from an H1
graph gives a homogeneous comparison on the whole comparison ball.
The correction is constructed and its gradient energy is estimated.
-/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem constant_bilin_eq_sum
    (matrix : CovariantTensor) (ellipticity matrixBound : ℝ)
    (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound)
    (hbound : ∀ row column, |matrix row column| ≤ matrixBound)
    (hcoercive : ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (Elliptic.matrixCLM matrix vector) vector)
    (region : Set SpatialPoint) (first second : H01 region) :
    (constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive).toEllipticCoeff.bilin region first second =
        ∑ row, ∑ column, matrix row column *
          inner ℝ ((first : H1amb region) row.succ) ((second : H1amb region) column.succ) := by
  let operator := constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive
  have haction (row column : SpatialIndex) (value : L2D region) :
      operator.toEllipticCoeff.actL row column value = matrix row column • value := by
    apply Lp.ext
    filter_upwards [operator.toEllipticCoeff.actL_coeFn row column value,
      Lp.coeFn_smul (matrix row column) value] with point hfirst hsecond
    exact hfirst.trans hsecond.symm
  rw [EllipticCoeff.bilin_apply]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro column _
  rw [haction, real_inner_smul_left]

theorem exists_weak_harmonic_replacement
    (matrix : CovariantTensor) (ellipticity matrixBound : ℝ)
    (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound)
    (hbound : ∀ row column, |matrix row column| ≤ matrixBound)
    (hcoercive : ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (Elliptic.matrixCLM matrix vector) vector)
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (residual : SpatialIndex → L2D (ball center radius))
    (hequation : ∀ test : H01 (ball center radius),
      (∑ row, ∑ column, matrix row column *
        inner ℝ (graph row.succ) ((test : H1amb (ball center radius)) column.succ)) =
        ∑ index, inner ℝ (residual index) ((test : H1amb (ball center radius)) index.succ)) :
    ∃ correction : H01 (ball center radius),
      let harmonic := graph - (correction : H1amb (ball center radius))
      harmonic ∈ W12 (ball center radius) ∧
      (∀ test : H01 (ball center radius),
        (∑ row, ∑ column, matrix row column *
          inner ℝ (harmonic row.succ) ((test : H1amb (ball center radius)) column.succ)) = 0) ∧
      (∑ index : SpatialIndex, ‖(correction : H1amb (ball center radius)) index.succ‖ ^ 2) ≤
        ellipticity⁻¹ ^ 2 * ∑ index : SpatialIndex, ‖residual index‖ ^ 2 := by
  obtain ⟨correction, hcorrection, henergy⟩ := exists_constant_divergence_comparison matrix
    ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive center hradius residual
  refine ⟨correction, ?_⟩
  dsimp only
  refine ⟨(W12 (ball center radius)).sub_mem hgraph
    (H01_le_W12 (ball center radius) correction.property), ?_, henergy⟩
  intro test
  have hcorrectionEquation := hcorrection test
  rw [constant_bilin_eq_sum] at hcorrectionEquation
  simp only [PiLp.sub_apply, inner_sub_left, mul_sub, Finset.sum_sub_distrib]
  rw [hequation test, hcorrectionEquation, sub_self]

end

end JSPPenrose.CompactFlatHessian
