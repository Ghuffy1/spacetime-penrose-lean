module

public import JSPPenrose.WeakHarmonicReplacement

/-!
Freezing the coefficient in an actual weak flux equation constructs
an H01 correction. Subtracting it gives a homogeneous constant-matrix
H1 graph. The residual and its energy retain the original flux classes.
-/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

def constantGradientFlux (matrix : CovariantTensor) {region : Set SpatialPoint}
    (graph : H1amb region) (column : SpatialIndex) : L2D region :=
  ∑ row, matrix row column • graph row.succ

theorem constantGradientFlux_pairing (matrix : CovariantTensor) {region : Set SpatialPoint}
    (graph test : H1amb region) :
    (∑ column, inner ℝ (constantGradientFlux matrix graph column) (test column.succ)) =
      ∑ row, ∑ column, matrix row column * inner ℝ (graph row.succ) (test column.succ) := by
  simp only [constantGradientFlux, sum_inner, real_inner_smul_left]
  exact Finset.sum_comm

theorem exists_frozen_coefficient_comparison
    (matrix : CovariantTensor) (ellipticity matrixBound : ℝ)
    (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound)
    (hbound : ∀ row column, |matrix row column| ≤ matrixBound)
    (hcoercive : ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (Elliptic.matrixCLM matrix vector) vector)
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (flux forcing : SpatialIndex → L2D (ball center radius))
    (hequation : ∀ test : H01 (ball center radius),
      (∑ index, inner ℝ (flux index) ((test : H1amb (ball center radius)) index.succ)) =
        ∑ index, inner ℝ (forcing index) ((test : H1amb (ball center radius)) index.succ)) :
    ∃ correction : H01 (ball center radius),
      let harmonic := graph - (correction : H1amb (ball center radius))
      harmonic ∈ W12 (ball center radius) ∧
      (∀ test : H01 (ball center radius),
        (∑ row, ∑ column, matrix row column * inner ℝ (harmonic row.succ)
          ((test : H1amb (ball center radius)) column.succ)) = 0) ∧
      (∑ index : SpatialIndex, ‖(correction : H1amb (ball center radius)) index.succ‖ ^ 2) ≤
        ellipticity⁻¹ ^ 2 * ∑ index : SpatialIndex,
          ‖constantGradientFlux matrix graph index - flux index + forcing index‖ ^ 2 := by
  let residual (index : SpatialIndex) := constantGradientFlux matrix graph index - flux index + forcing index
  have hresidual (test : H01 (ball center radius)) :
      (∑ row, ∑ column, matrix row column * inner ℝ (graph row.succ)
        ((test : H1amb (ball center radius)) column.succ)) =
        ∑ index, inner ℝ (residual index) ((test : H1amb (ball center radius)) index.succ) := by
    simp only [residual, inner_add_left, inner_sub_left, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, constantGradientFlux_pairing, hequation test]
    ring
  exact exists_weak_harmonic_replacement matrix ellipticity matrixBound hellipticity hmatrixBound
    hbound hcoercive center hradius graph hgraph residual hresidual

end

end JSPPenrose.CompactFlatHessian
