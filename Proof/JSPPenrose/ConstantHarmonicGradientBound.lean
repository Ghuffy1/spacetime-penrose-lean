module

public import JSPPenrose.UniformSPDHarmonicHolder

/-! A uniform pointwise gradient bound for constant-coefficient harmonic scalars. -/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff NNReal ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem exists_uniform_constant_harmonic_gradient_bound
    (ellipticity operatorBound : ℝ) (hellipticity : 0 < ellipticity)
    (hoperatorBound : 0 ≤ operatorBound) :
    ∃ constant ≥ (0 : ℝ), ∀ (matrix : CovariantTensor) (function : SpatialPoint → ℝ),
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        inner ℝ (Elliptic.matrixCLM matrix vector) vector) →
      ‖Elliptic.matrixCLM matrix‖ ≤ operatorBound →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        principalValue (fun _ => matrix) function point = 0) →
      ∀ point ∈ closedBall (0 : SpatialPoint) (1 / 4),
        ‖gradient function point‖ ^ 2 ≤ constant *
          ∫ other in closedBall (0 : SpatialPoint) 2, ‖gradient function other‖ ^ 2 := by
  obtain ⟨holder, hholder⟩ :=
    exists_uniform_spd_harmonic_holder ellipticity operatorBound hellipticity hoperatorBound
  obtain ⟨pointwise, hpointwise, hsup⟩ := exists_uniform_sup_bound_of_holder_L2
    (0 : SpatialPoint) (radius := 1 / 4) (outerRadius := 1 / 2)
    (by norm_num) (by norm_num) holder
  refine ⟨3 * pointwise ^ 2, by positivity, ?_⟩
  intro matrix function hcoercive hoperator hsmooth hequation
  let energy := ∫ point in closedBall (0 : SpatialPoint) 2, ‖gradient function point‖ ^ 2
  have henergy : 0 ≤ energy := integral_nonneg fun _ => sq_nonneg _
  let size : ℝ≥0 := ⟨Real.sqrt energy, Real.sqrt_nonneg _⟩
  have hsize : (size : ℝ) ^ 2 = energy := Real.sq_sqrt henergy
  have hgradientContinuous : ContinuousOn (gradient function) (closedBall (0 : SpatialPoint) 2) :=
    fun point hpoint => (coordinate_gradient_contDiffAt_one
      ((hsmooth point hpoint).of_le (by simp))).continuousAt.continuousWithinAt
  have hgradientIntegral : IntegrableOn (fun point => ‖gradient function point‖ ^ 2)
      (closedBall (0 : SpatialPoint) 2) volume :=
    (hgradientContinuous.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)
  have hfirstSmooth (index : SpatialIndex) (point : SpatialPoint)
      (hpoint : point ∈ closedBall (0 : SpatialPoint) 2) :
      ContDiffAt ℝ (⊤ : ℕ∞) (partialD index function) point :=
    ((hsmooth point hpoint).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
  have hfirstOpen (index : SpatialIndex) :
      ∀ point ∈ ball (0 : SpatialPoint) 2,
        principalValue (fun _ => matrix) (partialD index function) point = 0 :=
    constant_principal_partial_harmonic matrix function 0 isOpen_ball
      (fun point hpoint => (hsmooth point (ball_subset_closedBall hpoint)).contDiffWithinAt)
      (fun point hpoint => hequation point (ball_subset_closedBall hpoint)) index
  have hfirstClosed (index : SpatialIndex) :
      ∀ point ∈ closedBall (0 : SpatialPoint) 2,
        principalValue (fun _ => matrix) (partialD index function) point = 0 := by
    have hprincipal : ContinuousOn
        (principalValue (fun _ => matrix) (partialD index function))
        (closedBall (0 : SpatialPoint) 2) := by
      apply ContinuousOn.neg
      apply continuousOn_finsetSum
      intro row _
      apply continuousOn_finsetSum
      intro column _
      apply continuousOn_const.mul
      intro point hpoint
      have hsecond := ((hfirstSmooth index point hpoint).fderiv_right
        (m := (⊤ : ℕ∞)) (by simp)).clm_apply
          (contDiffAt_const (c := EuclideanSpace.single column (1 : ℝ)))
      have hthird := (hsecond.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
        (contDiffAt_const (c := EuclideanSpace.single row (1 : ℝ)))
      exact hthird.continuousAt.continuousWithinAt
    exact Set.EqOn.of_subset_closure (hfirstOpen index) hprincipal continuousOn_const
      ball_subset_closedBall (by
        rw [closure_ball (0 : SpatialPoint) (show (2 : ℝ) ≠ 0 by norm_num)])
  have hcomponentEnergy (index : SpatialIndex) :
      (∫ point in closedBall (0 : SpatialPoint) 2, partialD index function point ^ 2) ≤ energy := by
    apply setIntegral_mono_on
      ((show ContinuousOn (fun x => partialD index function x ^ 2) (closedBall (0 : SpatialPoint) 2)
        from fun point hpoint => ((hfirstSmooth index point hpoint).continuousAt.pow 2).continuousWithinAt).integrableOn_compact
          (isCompact_closedBall _ _))
      hgradientIntegral isClosed_closedBall.measurableSet
    exact fun point _ => partial_sq_le_gradient_sq function index point
  have hcomponentSup (index : SpatialIndex) (point : SpatialPoint)
      (hpoint : point ∈ closedBall (0 : SpatialPoint) (1 / 4)) :
      |partialD index function point| ≤ pointwise * size := by
    have hcontinuous : ContinuousOn (partialD index function)
        (closedBall (0 : SpatialPoint) 2) :=
      fun point hpoint => (hfirstSmooth index point hpoint).continuousAt.continuousWithinAt
    have hmem := memLp_two_of_continuousOn_compact isOpen_ball.measurableSet
      (isCompact_closedBall (0 : SpatialPoint) 2)
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num : (1 / 2 : ℝ) ≤ 2)))
      hcontinuous
    have hnorm : eLpNorm (partialD index function) 2
        (volume.restrict (ball (0 : SpatialPoint) (1 / 2))) ≤ size := by
      apply eLpNorm_two_le_of_square_integral hmem size
      apply (setIntegral_mono_set
        ((hcontinuous.pow 2).integrableOn_compact (isCompact_closedBall _ _))
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun point hpoint =>
          closedBall_subset_closedBall (by norm_num : (1 / 2 : ℝ) ≤ 2)
            (ball_subset_closedBall hpoint))).trans
      rw [hsize]
      exact hcomponentEnergy index
    have hmodulus := hholder matrix (partialD index function) hcoercive hoperator
      (hfirstSmooth index) (hfirstClosed index) size (by rw [hsize]; exact hcomponentEnergy index)
    simpa only [Real.norm_eq_abs] using hsup (partialD index function) size
      (hcontinuous.mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num : (1 / 2 : ℝ) ≤ 2)))) hmem hnorm hmodulus point hpoint
  intro point hpoint
  calc
    ‖gradient function point‖ ^ 2 = ∑ index : SpatialIndex, partialD index function point ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [gradient_coordinate_apply, partialD_eq_partialDerivative]
    _ ≤ ∑ _index : SpatialIndex, (pointwise * (size : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro index _
      have h := hcomponentSup index point hpoint
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h
    _ = 3 * pointwise ^ 2 * energy := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, hsize]
      ring

end

end JSPPenrose.CompactFlatHessian
