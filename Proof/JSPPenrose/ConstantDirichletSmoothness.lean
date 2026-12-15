module

public import JSPPenrose.ConstantDirichletComparison
public import JSPPenrose.H1SemilinearInteriorC2
public import JSPPenrose.LocalSemilinearInteriorSmoothness

/-!
A smooth datum in the constant-coefficient Dirichlet comparison has a
smooth interior representative. The regularity argument is qualitative.
The numerical comparison estimates remain the explicit L2 estimates.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

def constantOperatorCoefficients
    (matrix : CovariantTensor) (ellipticity matrixBound : ℝ)
    (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound)
    (hbound : ∀ row column, |matrix row column| ≤ matrixBound)
    (hcoercive : ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ ⟪Elliptic.matrixCLM matrix vector, vector⟫)
    (order : ℕ) : IsCkCoeff
      (constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive).toEllipticCoeff order where
  contDiff _ _ := contDiff_const
  bound := fun _ => 0
  bound_nonneg _ := le_rfl
  iteratedFDeriv_bdd row column derivativeOrder hpositive _ point := by
    change ‖iteratedFDeriv ℝ derivativeOrder (fun _ : SpatialPoint => matrix row column) point‖ ≤ 0
    rw [iteratedFDeriv_const_of_ne (by omega : derivativeOrder ≠ 0) (matrix row column)]
    simp

theorem exists_smooth_constant_dirichlet_representative
    (matrix : CovariantTensor) (ellipticity matrixBound : ℝ)
    (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound)
    (hbound : ∀ row column, |matrix row column| ≤ matrixBound)
    (hcoercive : ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ ⟪Elliptic.matrixCLM matrix vector, vector⟫)
    (hsymmetric : (Elliptic.matrixCLM matrix : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (source : SpatialPoint → ℝ)
    (hsource : ∀ point ∈ closedBall center radius, ContDiffAt ℝ (⊤ : ℕ∞) source point) :
    ∃ function : H01 (ball center radius), ∃ representative : SpatialPoint → ℝ,
      IsLocalWeakSolution
        (constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive)
        (ball center radius) (function : H1amb (ball center radius))
          ((memLp_two_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall center radius)
            ball_subset_closedBall (fun point hpoint => (hsource point hpoint).continuousAt.continuousWithinAt)).toLp source) ∧
      ‖(function : H1amb (ball center radius)) 0‖ ≤
        ((2 * radius ^ 2 / 3) / ellipticity) *
          ‖(memLp_two_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall center radius)
            ball_subset_closedBall (fun point hpoint => (hsource point hpoint).continuousAt.continuousWithinAt)).toLp source‖ ∧
      (∑ index : SpatialIndex, ‖(function : H1amb (ball center radius)) index.succ‖ ^ 2) ≤
        ((2 * radius ^ 2 / 3) / ellipticity ^ 2) *
          ‖(memLp_two_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall center radius)
            ball_subset_closedBall (fun point hpoint => (hsource point hpoint).continuousAt.continuousWithinAt)).toLp source‖ ^ 2 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) representative (ball center (radius / 512)) ∧
      representative =ᵐ[volume.restrict (ball center (radius / 256))]
        ((function : H1amb (ball center radius)) 0 : SpatialPoint → ℝ) ∧
      LocalWeakSol (ball center (radius / 256)) (fun _ => matrix) (fun _ _ => 0) (fun _ => 0)
        source representative (fun index => partialD index representative) ∧
      ∀ index, partialD index representative =ᵐ[volume.restrict (ball center (radius / 256))]
        ((function : H1amb (ball center radius)) index.succ : SpatialPoint → ℝ) := by
  let operator := constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive
  let sourceMem : MemLp source 2 (volume.restrict (ball center radius)) :=
    memLp_two_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall center radius)
      ball_subset_closedBall (fun point hpoint => (hsource point hpoint).continuousAt.continuousWithinAt)
  obtain ⟨function, hsolution, hvalueBound, hgradientBound⟩ :=
    exists_constant_dirichlet_comparison matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive
      center hradius (sourceMem.toLp source)
  have hplain : LocalWeakSol (ball center radius) operator.a operator.b operator.c
      source ((function : H1amb (ball center radius)) 0)
      (fun index => (function : H1amb (ball center radius)) index.succ) :=
    (isLocalWeakSolution_iff_localWeakSol operator hsolution.1 EventuallyEq.rfl
      (fun _ => EventuallyEq.rfl) sourceMem.coeFn_toLp).mp hsolution
  have hpositive (vector : SpatialPoint) (hvector : vector ≠ 0) :
      0 < ⟪Elliptic.matrixCLM matrix vector, vector⟫ :=
    lt_of_lt_of_le (mul_pos hellipticity (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hvector))) (hcoercive vector)
  obtain ⟨representative, hC2, hrepresentative, hgradientRepresentative⟩ :=
    WeakRegularizedSource.exists_C2_representative_of_regularized_H1_solution operator
      (constantOperatorCoefficients matrix ellipticity matrixBound hellipticity hmatrixBound hbound hcoercive 3)
      rfl rfl center (radius := radius / 2) (outerRadius := radius) (by positivity) (by linarith)
      (fun _ => (1 : CovariantTensor)) (fun _ => 0) (fun _ => 1) source
      (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
      (fun point hpoint => (hsource point hpoint).of_le (by simp))
      (fun _ _ => by
        simpa only [Elliptic.matrixCLM, map_one, ContinuousLinearMap.toLinearMap_one] using
          (LinearMap.IsSymmetric.one (𝕜 := ℝ) (E := SpatialPoint)))
      (fun _ _ vector hvector => by
        simp only [Elliptic.matrixCLM, map_one, ContinuousLinearMap.one_apply, real_inner_self_eq_norm_sq]
        exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hvector))
      (fun _ _ => one_ne_zero) ((function : H1amb (ball center radius)) 0) (sourceMem.toLp source)
      (fun index => (function : H1amb (ball center radius)) index.succ)
      (fun index => hasWeakDerivOn_of_mem_W12 hsolution.1 index)
      (by simpa only [zero_mul, zero_add] using sourceMem.coeFn_toLp)
      (localWeakSol_congr_representatives operator EventuallyEq.rfl
        (Filter.EventuallyEq.symm sourceMem.coeFn_toLp)
        (fun _ => EventuallyEq.rfl) hplain)
  have hC2Radius : radius / 2 / 64 = radius / 128 := by ring
  rw [hC2Radius] at hC2 hrepresentative hgradientRepresentative
  have hsmall : ball center (radius / 256) ⊆ ball center (radius / 128) := ball_subset_ball (by linarith)
  have hsmallOriginal : ball center (radius / 256) ⊆ ball center radius := ball_subset_ball (by linarith)
  have hsmallPlain : LocalWeakSol (ball center (radius / 256)) (fun _ => matrix) (fun _ _ => 0) (fun _ => 0)
      source representative (fun index => partialD index representative) :=
    localWeakSol_congr_representatives operator
      (Filter.EventuallyEq.symm
        (ae_restrict_of_ae_restrict_of_subset hsmall hrepresentative)) EventuallyEq.rfl
      (fun index => Filter.EventuallyEq.symm
        (ae_restrict_of_ae_restrict_of_subset hsmall (hgradientRepresentative index)))
      (WeakComparison.localWeakSol_restrict hsmallOriginal hplain)
  have hsmooth := InteriorSobolevAlgebra.contDiffOn_infty_of_local_C2_regularized_solution
    (fun _ => matrix) (fun _ => (1 : CovariantTensor)) (fun _ => 0) (fun _ => 1) source representative
    (fun _ => 0) center (radius := radius / 512) (outerRadius := radius / 256) (by positivity) (by linarith)
    (fun _ _ => contDiffAt_const) (fun _ _ => hsymmetric) (fun _ _ => hpositive)
    (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
    (fun point hpoint => hsource point (ball_subset_closedBall (ball_subset_ball (by linarith) hpoint)))
    (fun _ _ => contDiffAt_const) (hC2.mono hsmall)
    (fun _ _ vector => by simp only [Elliptic.matrixCLM, map_one, ContinuousLinearMap.one_apply,
      real_inner_self_eq_norm_sq]; exact sq_nonneg _)
    (fun _ _ => one_ne_zero) (by simpa only [zero_mul, zero_add] using hsmallPlain)
  exact ⟨function, representative, hsolution, hvalueBound, hgradientBound, hsmooth,
    ae_restrict_of_ae_restrict_of_subset hsmall hrepresentative, hsmallPlain,
    fun index => ae_restrict_of_ae_restrict_of_subset hsmall (hgradientRepresentative index)⟩

end

end JSPPenrose.CompactFlatHessian
