module

public import PoissonPorts.ConstantHarmonicGraph
public import JSPPenrose.WeakComparisonC1

/-! The scalar L2 Dirichlet solution supplies a harmonic replacement with radius-scaled energy. -/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology
open EllipticPdes.Sobolev EllipticPdes.Regularity

/-- The scalar source is removed by an actual H01 correction, with its full L2 energy bound. -/
theorem exists_scalar_harmonic_replacement
    (matrix : CovariantTensor) (ellipticity matrixBound : ℝ)
    (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound)
    (hbound : ∀ row column, |matrix row column| ≤ matrixBound)
    (hcoercive : ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (Elliptic.matrixCLM matrix vector) vector)
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (graph : H1amb (ball center radius)) (source : L2D (ball center radius))
    (hsolution : IsLocalWeakSolution
      (constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive)
      (ball center radius) graph source) :
    ∃ correction : H01 (ball center radius),
      let harmonic := graph - (correction : H1amb (ball center radius))
      harmonic ∈ W12 (ball center radius) ∧
      (∀ test : H01 (ball center radius),
        (∑ row, ∑ column, matrix row column *
          inner ℝ (harmonic row.succ) ((test : H1amb (ball center radius)) column.succ)) = 0) ∧
      IsLocalWeakSolution
        (constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive)
        (ball center radius) harmonic 0 ∧
      (∑ index : SpatialIndex, ‖(correction : H1amb (ball center radius)) index.succ‖ ^ 2) ≤
        ((2 * radius ^ 2 / 3) / ellipticity ^ 2) * ‖source‖ ^ 2 := by
  let operator := constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive
  obtain ⟨correction, hcorrection, _hvalue, henergy⟩ :=
    exists_constant_dirichlet_comparison matrix ellipticity matrixBound hellipticity
      hmatrixBound hbound hcoercive center hradius source
  have hharmonic : IsLocalWeakSolution operator (ball center radius)
      (graph - (correction : H1amb (ball center radius))) 0 := by
    simpa only [sub_self] using WeakComparison.isLocalWeakSolution_sub hsolution hcorrection
  refine ⟨correction, hharmonic.1, ?_, hharmonic, henergy⟩
  intro test
  have hweak := hharmonic.weakForm test.property
  rw [constant_pairing_eq_sum] at hweak
  have hzero : (∫ point in ball center radius,
      ((0 : L2D (ball center radius)) : SpatialPoint → ℝ) point *
        ((test : H1amb (ball center radius)) 0 point)) = 0 := by
    calc
      _ = ∫ _point in ball center radius, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (ball center radius))]
          with point hpoint
        simp only [hpoint, Pi.zero_apply, zero_mul]
      _ = 0 := integral_zero _ _
  exact hweak.trans hzero

end

end JSPPenrose.CompactFlatHessian
