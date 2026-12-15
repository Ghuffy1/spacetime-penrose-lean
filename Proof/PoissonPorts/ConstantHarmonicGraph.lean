module

public import JSPPenrose.WeakHarmonicReplacement
public import JSPPenrose.ConstantDirichletSmoothness

/-!
A homogeneous constant-coefficient H1 graph has a smooth interior
representative. The conclusion uses the graph's original function and
gradient classes and needs no regularity premise on that graph.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem constant_pairing_eq_sum
    (matrix : CovariantTensor) (ellipticity matrixBound : ℝ)
    (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound)
    (hbound : ∀ row column, |matrix row column| ≤ matrixBound)
    (hcoercive : ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (Elliptic.matrixCLM matrix vector) vector)
    (region : Set SpatialPoint) (first second : H1amb region) :
    pairL (constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive)
      region first second =
        ∑ row, ∑ column, matrix row column * inner ℝ (first row.succ) (second column.succ) := by
  let operator := constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive
  have haction (row column : SpatialIndex) (value : L2D region) :
      operator.toEllipticCoeff.actL row column value = matrix row column • value := by
    apply Lp.ext
    filter_upwards [operator.toEllipticCoeff.actL_coeFn row column value,
      Lp.coeFn_smul (matrix row column) value] with point hfirst hsecond
    exact hfirst.trans hsecond.symm
  have hb (row : SpatialIndex) (value : L2D region) : operator.bAct row value = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [operator, constantOperator, zero_mul] using operator.norm_bAct_le row value
  have hc (value : L2D region) : operator.cAct value = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [operator, constantOperator, zero_mul] using operator.norm_cAct_le value
  change pairL operator region first second = _
  rw [pairL_apply]
  simp only [hb, hc, inner_zero_left, Finset.sum_const_zero, add_zero, haction, real_inner_smul_left]

theorem constant_harmonic_graph_isLocalWeakSolution
    (matrix : CovariantTensor) (ellipticity matrixBound : ℝ)
    (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound)
    (hbound : ∀ row column, |matrix row column| ≤ matrixBound)
    (hcoercive : ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (Elliptic.matrixCLM matrix vector) vector)
    (region : Set SpatialPoint) (graph : H1amb region) (hgraph : graph ∈ W12 region)
    (hequation : ∀ test : H01 region,
      (∑ row, ∑ column, matrix row column * inner ℝ (graph row.succ)
        ((test : H1amb region) column.succ)) = 0) :
    IsLocalWeakSolution
      (constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive)
      region graph 0 := by
  refine ⟨hgraph, ?_⟩
  intro test htest
  rw [constant_pairing_eq_sum]
  have h := hequation ⟨htest.testGraph, testGraph_mem_H01 htest⟩
  refine h.trans ?_
  symm
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict region)] with point hpoint
  simpa only [hpoint, Pi.zero_apply, zero_mul]

theorem exists_smooth_constant_harmonic_graph_representative
    (matrix : CovariantTensor) (ellipticity matrixBound : ℝ)
    (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound)
    (hbound : ∀ row column, |matrix row column| ≤ matrixBound)
    (hcoercive : ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (Elliptic.matrixCLM matrix vector) vector)
    (hsymmetric : (Elliptic.matrixCLM matrix : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (hequation : ∀ test : H01 (ball center radius),
      (∑ row, ∑ column, matrix row column * inner ℝ (graph row.succ)
        ((test : H1amb (ball center radius)) column.succ)) = 0) :
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) representative (ball center (radius / 512)) ∧
      (representative =ᵐ[volume.restrict (ball center (radius / 256))] graph 0) ∧
      (∀ index, partialD index representative =ᵐ[volume.restrict (ball center (radius / 256))]
        graph index.succ) ∧
      LocalWeakSol (ball center (radius / 256)) (fun _ => matrix) (fun _ _ => 0) (fun _ => 0)
        (fun _ => 0) representative (fun index => partialD index representative) := by
  let operator := constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive
  have hsolution := constant_harmonic_graph_isLocalWeakSolution matrix ellipticity matrixBound
    hellipticity hmatrixBound hbound hcoercive (ball center radius) graph hgraph hequation
  have hsource : (0 : L2D (ball center radius)) =ᵐ[volume.restrict (ball center radius)]
      (fun _ => 0) := Lp.coeFn_zero ℝ 2 (volume.restrict (ball center radius))
  have hplain : LocalWeakSol (ball center radius) operator.a operator.b operator.c
      (fun _ => 0) (graph 0) (fun index => graph index.succ) :=
    (isLocalWeakSolution_iff_localWeakSol operator hgraph EventuallyEq.rfl
      (fun _ => EventuallyEq.rfl) hsource).mp hsolution
  have hpositive (vector : SpatialPoint) (hvector : vector ≠ 0) :
      0 < inner ℝ (Elliptic.matrixCLM matrix vector) vector :=
    lt_of_lt_of_le (mul_pos hellipticity (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hvector)))
      (hcoercive vector)
  obtain ⟨representative, hC2, hvalue, hgradient⟩ :=
    WeakRegularizedSource.exists_C2_representative_of_regularized_H1_solution operator
      (constantOperatorCoefficients matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive 3)
      rfl rfl center (radius := radius / 2) (outerRadius := radius) (by positivity) (by linarith)
      (fun _ => (1 : CovariantTensor)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
      (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
      (fun _ _ => by
        simpa only [Elliptic.matrixCLM, map_one, ContinuousLinearMap.toLinearMap_one] using
          (LinearMap.IsSymmetric.one (𝕜 := ℝ) (E := SpatialPoint)))
      (fun _ _ vector hvector => by
        simp only [Elliptic.matrixCLM, map_one, ContinuousLinearMap.one_apply, real_inner_self_eq_norm_sq]
        exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hvector))
      (fun _ _ => one_ne_zero) (graph 0) (0 : L2D (ball center radius))
      (fun index => graph index.succ) (fun index => hasWeakDerivOn_of_mem_W12 hgraph index)
      (by simpa only [zero_mul, zero_add] using hsource)
      (localWeakSol_congr_representatives operator EventuallyEq.rfl hsource.symm (fun _ => EventuallyEq.rfl) hplain)
  rw [show radius / 2 / 64 = radius / 128 by ring] at hC2 hvalue hgradient
  have hsmall : ball center (radius / 256) ⊆ ball center (radius / 128) :=
    ball_subset_ball (by linarith)
  have hsmallOuter : ball center (radius / 256) ⊆ ball center radius := ball_subset_ball (by linarith)
  have hlocal : LocalWeakSol (ball center (radius / 256)) (fun _ => matrix) (fun _ _ => 0)
      (fun _ => 0) (fun _ => 0) representative (fun index => partialD index representative) :=
    localWeakSol_congr_representatives operator
      (ae_restrict_of_ae_restrict_of_subset hsmall hvalue.symm) EventuallyEq.rfl
      (fun index => (ae_restrict_of_ae_restrict_of_subset hsmall (hgradient index).symm))
      (WeakComparison.localWeakSol_restrict hsmallOuter hplain)
  have hsmooth := InteriorSobolevAlgebra.contDiffOn_infty_of_local_C2_regularized_solution
    (fun _ => matrix) (fun _ => (1 : CovariantTensor)) (fun _ => 0) (fun _ => 1) (fun _ => 0)
    representative (fun _ => 0) center (radius := radius / 512) (outerRadius := radius / 256)
    (by positivity) (by linarith) (fun _ _ => contDiffAt_const) (fun _ _ => hsymmetric)
    (fun _ _ => hpositive) (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
    (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
    (hC2.mono hsmall)
    (fun _ _ vector => by
      simp only [Elliptic.matrixCLM, map_one, ContinuousLinearMap.one_apply, real_inner_self_eq_norm_sq]
      exact sq_nonneg _)
    (fun _ _ => one_ne_zero) (by simpa only [zero_mul, zero_add] using hlocal)
  exact ⟨representative, hsmooth, ae_restrict_of_ae_restrict_of_subset hsmall hvalue,
    fun index => ae_restrict_of_ae_restrict_of_subset hsmall (hgradient index), hlocal⟩

end

end JSPPenrose.CompactFlatHessian
