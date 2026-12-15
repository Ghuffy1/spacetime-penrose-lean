module

public import JSPPenrose.UniformSPDHarmonicEnergy

/-! Uniform scalar Holder control for constant uniformly elliptic matrices. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem exists_uniform_spd_harmonic_holder
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ constant : ℝ≥0, ∀ (matrix : CovariantTensor) (function : SpatialPoint → ℝ),
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        ⟪Elliptic.matrixCLM matrix vector, vector⟫) →
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        principalValue (fun _ => matrix) function point = 0) →
      ∀ size : ℝ≥0,
      (∫ point in closedBall (0 : SpatialPoint) 2, function point ^ 2) ≤ (size : ℝ) ^ 2 →
      HolderOnWith (constant * size) (1 / 2 : ℝ≥0) function (ball (0 : SpatialPoint) (1 / 2)) := by
  obtain ⟨gradientConstant, hgradientConstant, hessianConstant, hhessianConstant, henergy⟩ :=
    exists_uniform_spd_harmonic_hessian_energy ellipticity matrixBound hellipticity hmatrixBound
  obtain ⟨embeddingConstant, hembedding⟩ := exists_uniform_holder_on_ball_of_second_weak_derivatives
    (0 : SpatialPoint) (radius := 1 / 2) (outerRadius := 1) (by norm_num) (by norm_num)
  let energyConstant : ℝ≥0 := ⟨Real.sqrt (1 + gradientConstant + hessianConstant), Real.sqrt_nonneg _⟩
  refine ⟨embeddingConstant * energyConstant, ?_⟩
  intro matrix function hcoercive hoperator hfunction hequation size hsize
  obtain ⟨hgradient, hhessian⟩ := henergy matrix function hcoercive hoperator hfunction hequation
  have hsubset : closedBall (0 : SpatialPoint) 1 ⊆ closedBall (0 : SpatialPoint) 2 :=
    closedBall_subset_closedBall (by norm_num)
  have hfirstSmooth (index : SpatialIndex) (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) 1) :
      ContDiffAt ℝ (⊤ : ℕ∞) (partialD index function) point :=
    ((hfunction point (hsubset hpoint)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
  have hsecondSmooth (first second : SpatialIndex) (point : SpatialPoint)
      (hpoint : point ∈ closedBall (0 : SpatialPoint) 1) :
      ContDiffAt ℝ (⊤ : ℕ∞) (partialD second (partialD first function)) point :=
    ((hfirstSmooth first point hpoint).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
  have hcontinuous : ContinuousOn function (closedBall (0 : SpatialPoint) 1) :=
    fun point hpoint => (hfunction point (hsubset hpoint)).continuousAt.continuousWithinAt
  have hfirstContinuous (index : SpatialIndex) : ContinuousOn (partialD index function)
      (closedBall (0 : SpatialPoint) 1) :=
    fun point hpoint => (hfirstSmooth index point hpoint).continuousAt.continuousWithinAt
  have hsecondContinuous (first second : SpatialIndex) :
      ContinuousOn (partialD second (partialD first function)) (closedBall (0 : SpatialPoint) 1) :=
    fun point hpoint => (hsecondSmooth first second point hpoint).continuousAt.continuousWithinAt
  have hmem : MemLp function 2 (volume.restrict (ball (0 : SpatialPoint) 1)) :=
    memLp_two_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall _ _)
      ball_subset_closedBall hcontinuous
  have hfirstMem (index : SpatialIndex) : MemLp (partialD index function) 2
      (volume.restrict (ball (0 : SpatialPoint) 1)) :=
    memLp_two_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall _ _)
      ball_subset_closedBall (hfirstContinuous index)
  have hsecondMem (first second : SpatialIndex) :
      MemLp (partialD second (partialD first function)) 2 (volume.restrict (ball (0 : SpatialPoint) 1)) :=
    memLp_two_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall _ _)
      ball_subset_closedBall (hsecondContinuous first second)
  have hgradientContinuous : ContinuousOn (gradient function) (closedBall (0 : SpatialPoint) (7 / 4)) :=
    fun point hpoint => (coordinate_gradient_contDiffAt_one
      ((hfunction point (closedBall_subset_closedBall (by norm_num) hpoint)).of_le (by simp))).continuousAt.continuousWithinAt
  have hgradientIntegrable : IntegrableOn (fun point => ‖gradient function point‖ ^ 2)
      (closedBall (0 : SpatialPoint) (7 / 4)) volume :=
    (hgradientContinuous.norm.pow 2).integrableOn_compact (μ := volume) (isCompact_closedBall _ _)
  have hhessianContinuous : ContinuousOn (hessianSquare function) (closedBall (0 : SpatialPoint) (3 / 2)) := by
    apply continuousOn_finsetSum
    intro row _
    apply continuousOn_finsetSum
    intro column _ point hpoint
    have hp := closedBall_subset_closedBall (by norm_num : (3 / 2 : ℝ) ≤ 2) hpoint
    have hfirst : ContDiffAt ℝ (⊤ : ℕ∞) (partialD column function) point :=
      ((hfunction point hp).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
    exact (((hfirst.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const).continuousAt.pow
      2).continuousWithinAt
  have hhessianIntegrable : IntegrableOn (hessianSquare function)
      (closedBall (0 : SpatialPoint) (3 / 2)) volume :=
    hhessianContinuous.integrableOn_compact (μ := volume) (isCompact_closedBall _ _)
  let bound : ℝ≥0 := energyConstant * size
  have hboundSquare : (bound : ℝ) ^ 2 = (1 + gradientConstant + hessianConstant) * (size : ℝ) ^ 2 := by
    change (Real.sqrt (1 + gradientConstant + hessianConstant) * (size : ℝ)) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hfirstBound (index : SpatialIndex) : eLpNorm (partialD index function) 2
      (volume.restrict (ball (0 : SpatialPoint) 1)) ≤ (bound : ℝ≥0∞) := by
    apply eLpNorm_two_le_of_square_integral (hfirstMem index) bound
    have hcomponent := setIntegral_mono_on (hfirstMem index).integrable_sq
      (hgradientIntegrable.mono_set (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))))
      isOpen_ball.measurableSet (fun point _ => partial_sq_le_gradient_sq function index point)
    have hlocal : (∫ point in ball (0 : SpatialPoint) 1, ‖gradient function point‖ ^ 2) ≤
        ∫ point in closedBall (0 : SpatialPoint) (7 / 4), ‖gradient function point‖ ^ 2 :=
      setIntegral_mono_set hgradientIntegrable (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun point hpoint =>
          closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 7 / 4) (ball_subset_closedBall hpoint))
    have hscaled := mul_le_mul_of_nonneg_left hsize hgradientConstant
    rw [hboundSquare]
    nlinarith only [hcomponent, hlocal, hgradient, hscaled, sq_nonneg (size : ℝ),
      mul_nonneg hhessianConstant (sq_nonneg (size : ℝ))]
  have hsecondBound (first second : SpatialIndex) :
      eLpNorm (partialD second (partialD first function)) 2
        (volume.restrict (ball (0 : SpatialPoint) 1)) ≤ (bound : ℝ≥0∞) := by
    apply eLpNorm_two_le_of_square_integral (hsecondMem first second) bound
    have hcomponent := setIntegral_mono_on (hsecondMem first second).integrable_sq
      (hhessianIntegrable.mono_set (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))))
      isOpen_ball.measurableSet (fun point _ => scalar_square_le_hessianSquare function second first point)
    have hlocal : (∫ point in ball (0 : SpatialPoint) 1, hessianSquare function point) ≤
        ∫ point in closedBall (0 : SpatialPoint) (3 / 2), hessianSquare function point :=
      setIntegral_mono_set hhessianIntegrable
        (Eventually.of_forall fun _ => hessianSquare_nonnegative _ _)
        (Eventually.of_forall fun point hpoint =>
          closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 3 / 2) (ball_subset_closedBall hpoint))
    have hscaled := mul_le_mul_of_nonneg_left hsize hhessianConstant
    rw [hboundSquare]
    nlinarith only [hcomponent, hlocal, hhessian, hscaled, sq_nonneg (size : ℝ),
      mul_nonneg hgradientConstant (sq_nonneg (size : ℝ))]
  have hweak : HasWeakGradOn (ball (0 : SpatialPoint) 1) function (fun index => partialD index function) :=
    hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball (fun point hpoint =>
      ((hfunction point (hsubset (ball_subset_closedBall hpoint))).of_le (by simp)).contDiffWithinAt)
  have hweakFirst (index : SpatialIndex) : HasWeakGradOn (ball (0 : SpatialPoint) 1)
      (partialD index function) (fun second => partialD second (partialD index function)) :=
    hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball (fun point hpoint =>
      ((hfirstSmooth index point (ball_subset_closedBall hpoint)).of_le (by simp)).contDiffWithinAt)
  have hholder := hembedding function (fun index => partialD index function)
    (fun first second => partialD second (partialD first function))
    (hcontinuous.mono ball_subset_closedBall) hweak hweakFirst hmem hfirstMem hsecondMem
    bound hfirstBound hsecondBound
  simpa only [bound, mul_assoc] using hholder


end

end JSPPenrose.CompactFlatHessian
