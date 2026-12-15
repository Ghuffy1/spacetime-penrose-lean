module

public import JSPPenrose.UniformEnergyFirstJet
public import Mathlib.Topology.MetricSpace.Holder

/-!
An L2-to-Hölder estimate for a smooth solution of a constant-coefficient
homogeneous equation whose principal matrix is close to the identity.
The uniform constant is chosen before the matrix and solution.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

private def energyCutoff : ContDiffBump (0 : SpatialPoint) where
  rIn := 15 / 8
  rOut := 31 / 16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def hessianCutoff : ContDiffBump (0 : SpatialPoint) where
  rIn := 13 / 8
  rOut := 7 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem constant_principal_test (matrix : CovariantTensor)
    (function cutoff : SpatialPoint → ℝ)
    (hcutoff : ContDiff ℝ (⊤ : ℕ∞) cutoff) (hsupport : HasCompactSupport cutoff)
    (hfunction : ∀ point ∈ tsupport cutoff, ContDiffAt ℝ 2 function point)
    (hequation : ∀ point ∈ tsupport cutoff,
      principalValue (fun _ => matrix) function point = 0) :
    (∫ point, fderiv ℝ (fun other => cutoff other ^ 2 * function other) point
      (Elliptic.matrixCLM matrix (gradient function point)) -
        cutoff point ^ 2 * function point * (0 : ℝ)) = 0 := by
  let test := fun point => cutoff point ^ 2 * function point
  have htest : ContDiff ℝ 1 test := by
    apply contDiff_iff_contDiffAt.mpr
    intro point
    by_cases hpoint : point ∈ tsupport cutoff
    · have hcutoffAt : ContDiffAt ℝ 2 cutoff point :=
        hcutoff.contDiffAt.of_le (by simp)
      exact ((hcutoffAt.pow 2).mul (hfunction point hpoint)).of_le (by norm_num)
    · have hzero : cutoff =ᶠ[𝓝 point] (0 : SpatialPoint → ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hpoint
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hzero] with other hother
      simp only [test, hother, Pi.zero_apply, zero_pow two_ne_zero, zero_mul]
  have htestSubset : tsupport test ⊆ tsupport cutoff := by
    apply closure_mono
    intro point hpoint
    by_contra hzero
    exact hpoint (by simp only [test, not_ne_iff.mp hzero, zero_pow two_ne_zero, zero_mul])
  have htestSupport : HasCompactSupport test :=
    hsupport.of_isClosed_subset (isClosed_tsupport test) htestSubset
  have hidentity := integral_test_of_nondivergence (fun _ => matrix) (fun _ => 0)
    function (fun _ => 0) test htest htestSupport (fun _ _ => contDiffAt_const)
    (fun point hpoint => hfunction point (htestSubset hpoint)) (fun point hpoint => by
      rw [Elliptic.nondivOperator, ← principalValue_eq_negative_trace
        (coefficient := fun _ => matrix) (hfunction point (htestSubset hpoint))]
      simpa using hequation point (htestSubset hpoint))
  simpa only [test, divergenceSource, partialD, fderiv_const_apply, ContinuousLinearMap.zero_apply,
    map_zero, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero] using hidentity

theorem exists_uniform_constant_harmonic_gradient_energy
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ constant ≥ (0 : ℝ), ∀ (matrix : CovariantTensor) (function : SpatialPoint → ℝ),
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        ⟪Elliptic.matrixCLM matrix vector, vector⟫) →
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ 2 function point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        principalValue (fun _ => matrix) function point = 0) →
      (∫ point in closedBall (0 : SpatialPoint) (7 / 4), ‖gradient function point‖ ^ 2) ≤
        constant * (∫ point in closedBall (0 : SpatialPoint) 2, function point ^ 2) := by
  obtain ⟨cutoffBound, hcutoffBound, hcutoffDerivatives⟩ :=
    energyCutoff.hasCompactSupport.exists_bound_iteratedFDeriv energyCutoff.contDiff 1
  let coefficient := ((1 / 2 : ℝ) + 4 * matrixBound ^ 2 / ellipticity) * cutoffBound ^ 2
  let constant := coefficient / (ellipticity / 2)
  have hcoefficient : 0 ≤ coefficient := by dsimp [coefficient]; positivity
  refine ⟨constant, by dsimp [constant]; positivity, ?_⟩
  intro matrix function hcoercive hoperator hfunction hequation
  have hsupport : tsupport energyCutoff ⊆ closedBall (0 : SpatialPoint) 2 := by
    rw [energyCutoff.tsupport_eq]
    exact closedBall_subset_closedBall (by norm_num [energyCutoff])
  have henergy := smooth_cutoff_energy_of_divergence_identity
    (fun _ => Elliptic.matrixCLM matrix) function (fun _ => 0) energyCutoff
    (fun point hpoint => hfunction point (hsupport hpoint)) energyCutoff.contDiff
    energyCutoff.hasCompactSupport continuousOn_const continuousOn_const hellipticity 0 matrixBound 0
    (by rfl) (fun _ _ => hcoercive) (fun _ _ => hoperator) (by intro point _; simp)
    (constant_principal_test matrix function energyCutoff energyCutoff.contDiff energyCutoff.hasCompactSupport
      (fun point hpoint => hfunction point (hsupport hpoint))
      (fun point hpoint => hequation point (hsupport hpoint)))
  have hfunctionContinuous : ContinuousOn function (closedBall (0 : SpatialPoint) 2) :=
    fun point hpoint => (hfunction point hpoint).continuousAt.continuousWithinAt
  have hfunctionSquare := (hfunctionContinuous.pow 2).integrableOn_compact
    (μ := volume) (isCompact_closedBall _ _)
  change IntegrableOn (fun point => function point ^ 2)
    (closedBall (0 : SpatialPoint) 2) volume at hfunctionSquare
  have hgradientContinuous : ContinuousOn (gradient function) (tsupport energyCutoff) :=
    fun point hpoint => (coordinate_gradient_contDiffAt_one
      (hfunction point (hsupport hpoint))).continuousAt.continuousWithinAt
  have hcutoffGradient : Continuous (gradient energyCutoff) := by
    change Continuous (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderiv ℝ energyCutoff point))
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp
      ((energyCutoff.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  have hgradientWeightZero (point : SpatialPoint) (hpoint : point ∉ tsupport energyCutoff) :
      ‖gradient energyCutoff point‖ ^ 2 = 0 := by
    rw [gradient, fderiv_of_notMem_tsupport ℝ hpoint, map_zero, norm_zero, zero_pow two_ne_zero]
  have hvalueIntegral : Integrable (fun point => energyCutoff point ^ 2 * function point ^ 2) :=
    integrable_of_tsupport_subset_compact _ _ energyCutoff.hasCompactSupport
      ((energyCutoff.continuous.pow 2).continuousOn.mul
        ((hfunctionContinuous.mono hsupport).pow 2)) (by
          intro point hpoint
          by_contra houtside
          exact hpoint (by simp only [image_eq_zero_of_notMem_tsupport houtside,
            zero_pow two_ne_zero, zero_mul]))
  have hcutoffIntegral : Integrable (fun point => function point ^ 2 * ‖gradient energyCutoff point‖ ^ 2) :=
    integrable_of_tsupport_subset_compact _ _ energyCutoff.hasCompactSupport
      (((hfunctionContinuous.mono hsupport).pow 2).mul (hcutoffGradient.norm.pow 2).continuousOn) (by
        intro point hpoint
        by_contra houtside
        apply hpoint
        change function point ^ 2 * ‖gradient energyCutoff point‖ ^ 2 = 0
        rw [hgradientWeightZero point houtside, mul_zero])
  have hgradientIntegral : Integrable (fun point => energyCutoff point ^ 2 * ‖gradient function point‖ ^ 2) :=
    integrable_of_tsupport_subset_compact _ _ energyCutoff.hasCompactSupport
      ((energyCutoff.continuous.pow 2).continuousOn.mul (hgradientContinuous.norm.pow 2)) (by
        intro point hpoint
        by_contra houtside
        exact hpoint (by simp only [image_eq_zero_of_notMem_tsupport houtside,
          zero_pow two_ne_zero, zero_mul]))
  have hcutoffValue (point : SpatialPoint) : |energyCutoff point| ≤ cutoffBound := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hcutoffDerivatives 0 (by norm_num) point
  have hcutoffDerivative (point : SpatialPoint) : ‖gradient energyCutoff point‖ ≤ cutoffBound := by
    rw [← norm_fderiv_eq_norm_gradient]
    simpa only [norm_iteratedFDeriv_one] using hcutoffDerivatives 1 le_rfl point
  have hvalueBound : (∫ point, energyCutoff point ^ 2 * function point ^ 2) ≤
      cutoffBound ^ 2 * (∫ point in closedBall (0 : SpatialPoint) 2, function point ^ 2) := by
    have hzero (point : SpatialPoint) (hpoint : point ∉ closedBall (0 : SpatialPoint) 2) :
        energyCutoff point ^ 2 * function point ^ 2 = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsupport h)),
        zero_pow two_ne_zero, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    have hbound := setIntegral_mono_on hvalueIntegral.integrableOn
      (hfunctionSquare.const_mul (cutoffBound ^ 2)) isClosed_closedBall.measurableSet
      (fun point _ => mul_le_mul_of_nonneg_right
        (by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hcutoffBound).mpr (hcutoffValue point))
        (sq_nonneg _))
    simpa only [integral_const_mul] using hbound
  have hcutoffBoundIntegral : (∫ point, function point ^ 2 * ‖gradient energyCutoff point‖ ^ 2) ≤
      cutoffBound ^ 2 * (∫ point in closedBall (0 : SpatialPoint) 2, function point ^ 2) := by
    have hzero (point : SpatialPoint) (hpoint : point ∉ closedBall (0 : SpatialPoint) 2) :
        function point ^ 2 * ‖gradient energyCutoff point‖ ^ 2 = 0 := by
      rw [hgradientWeightZero point (fun h => hpoint (hsupport h)), mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    have hbound := setIntegral_mono_on hcutoffIntegral.integrableOn
      (hfunctionSquare.const_mul (cutoffBound ^ 2)) isClosed_closedBall.measurableSet
      (fun point _ => by
        have h := (sq_le_sq₀ (norm_nonneg _) hcutoffBound).mpr (hcutoffDerivative point)
        nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (function point))])
    simpa only [integral_const_mul] using hbound
  have hlocal : (∫ point in closedBall (0 : SpatialPoint) (7 / 4), ‖gradient function point‖ ^ 2) ≤
      ∫ point, energyCutoff point ^ 2 * ‖gradient function point‖ ^ 2 := by
    have hone (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) (7 / 4)) :
        energyCutoff point = 1 := energyCutoff.one_of_mem_closedBall
      (closedBall_subset_closedBall (by norm_num [energyCutoff]) hpoint)
    have heq : (∫ point in closedBall (0 : SpatialPoint) (7 / 4), ‖gradient function point‖ ^ 2) =
        ∫ point in closedBall (0 : SpatialPoint) (7 / 4),
          energyCutoff point ^ 2 * ‖gradient function point‖ ^ 2 := by
      apply setIntegral_congr_fun isClosed_closedBall.measurableSet
      intro point hpoint
      change ‖gradient function point‖ ^ 2 =
        energyCutoff point ^ 2 * ‖gradient function point‖ ^ 2
      rw [hone point hpoint, one_pow, one_mul]
    rw [heq]
    exact setIntegral_le_integral hgradientIntegral
      (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hcombine := add_le_add
    (mul_le_mul_of_nonneg_left hvalueBound (by positivity : 0 ≤ (1 / 2 : ℝ)))
    (mul_le_mul_of_nonneg_left hcutoffBoundIntegral (by positivity : 0 ≤ 4 * matrixBound ^ 2 / ellipticity))
  have hlocalScaled := mul_le_mul_of_nonneg_left hlocal (by positivity : 0 ≤ ellipticity / 2)
  simp only [zero_pow two_ne_zero, zero_div, zero_add, zero_mul, add_zero] at henergy
  have hfinal : (∫ point in closedBall (0 : SpatialPoint) (7 / 4), ‖gradient function point‖ ^ 2) ≤
      coefficient * (∫ point in closedBall (0 : SpatialPoint) 2, function point ^ 2) /
        (ellipticity / 2) := by
    apply (le_div_iff₀' (by positivity : 0 < ellipticity / 2)).mpr
    dsimp [coefficient]
    nlinarith only [henergy, hcombine, hlocalScaled]
  simpa only [constant, div_mul_eq_mul_div] using hfinal

theorem exists_uniform_constant_harmonic_hessian_energy
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ gradientConstant ≥ (0 : ℝ), ∃ hessianConstant ≥ (0 : ℝ),
      ∀ (matrix : CovariantTensor) (function : SpatialPoint → ℝ),
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        ⟪Elliptic.matrixCLM matrix vector, vector⟫) →
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      (∀ row column, |matrix row column| ≤ matrixBound) →
      (∀ row column, |matrix row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        principalValue (fun _ => matrix) function point = 0) →
      (∫ point in closedBall (0 : SpatialPoint) (7 / 4), ‖gradient function point‖ ^ 2) ≤
        gradientConstant * (∫ point in closedBall (0 : SpatialPoint) 2, function point ^ 2) ∧
      (∫ point in closedBall (0 : SpatialPoint) (3 / 2), hessianSquare function point) ≤
        hessianConstant * (∫ point in closedBall (0 : SpatialPoint) 2, function point ^ 2) := by
  obtain ⟨gradientConstant, hgradientConstant, hgradient⟩ :=
    exists_uniform_constant_harmonic_gradient_energy ellipticity matrixBound hellipticity hmatrixBound
  obtain ⟨cutoffBound, hcutoffBound, hcutoffDerivatives⟩ :=
    hessianCutoff.hasCompactSupport.exists_bound_iteratedFDeriv hessianCutoff.contDiff 2
  let hessianConstant := 5184 * matrixBound ^ 2 * cutoffBound ^ 2 * gradientConstant +
    1296 * matrixBound ^ 2 * cutoffBound ^ 2
  refine ⟨gradientConstant, hgradientConstant, hessianConstant, by dsimp [hessianConstant]; positivity, ?_⟩
  intro matrix function hcoercive hoperator hentries hclose hfunction hequation
  have hgradientEstimate := hgradient matrix function hcoercive hoperator
    (fun point hpoint => (hfunction point hpoint).of_le (by simp)) hequation
  refine ⟨hgradientEstimate, ?_⟩
  have hsupport : tsupport hessianCutoff = closedBall (0 : SpatialPoint) (7 / 4) := hessianCutoff.tsupport_eq
  have hsubset : tsupport hessianCutoff ⊆ closedBall (0 : SpatialPoint) 2 := by
    rw [hsupport]
    exact closedBall_subset_closedBall (by norm_num)
  have hcutoffValue (point : SpatialPoint) : |hessianCutoff point| ≤ cutoffBound := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hcutoffDerivatives 0 (by norm_num) point
  have hcutoffFirst (point : SpatialPoint) (row : SpatialIndex) :
      |partialD row hessianCutoff point| ≤ cutoffBound := by
    have hfirst : ‖fderiv ℝ hessianCutoff point‖ ≤ cutoffBound := by
      simpa only [norm_iteratedFDeriv_one] using hcutoffDerivatives 1 (by norm_num) point
    simpa only [← partialD_eq_partialDerivative, Real.norm_eq_abs] using
      (norm_partialDerivative_le hessianCutoff point row).trans hfirst
  have hcutoffSecond (point : SpatialPoint) (row column : SpatialIndex) :
      |partialD row (partialD column hessianCutoff) point| ≤ cutoffBound := by
    have hcutoffAt : ContDiffAt ℝ 2 (hessianCutoff : SpatialPoint → ℝ) point :=
      hessianCutoff.contDiffAt
    simpa only [← partialD_eq_partialDerivative, Real.norm_eq_abs] using
      (norm_secondPartialDerivative_le hcutoffAt row column).trans
        (hcutoffDerivatives 2 le_rfl point)
  have hlocal := local_hessian_energy_bound (fun _ => matrix) (fun _ => 0)
    hessianCutoff function (fun _ => 0) hessianCutoff.contDiff hessianCutoff.hasCompactSupport
    (fun point hpoint => hfunction point (hsubset hpoint)) continuousOn_const continuousOn_const
    (closedBall (0 : SpatialPoint) (3 / 2)) isClosed_closedBall.measurableSet
    (fun point hpoint => hessianCutoff.eventuallyEq_one_of_mem_ball
      (closedBall_subset_ball (by norm_num : (3 / 2 : ℝ) < 13 / 8) hpoint))
    matrixBound cutoffBound cutoffBound cutoffBound 0 hmatrixBound hcutoffBound hcutoffBound hcutoffBound le_rfl
    (fun _ _ => hclose) (fun _ _ => hentries) hcutoffValue hcutoffFirst hcutoffSecond
    (by intro _ _; simp) (fun point hpoint => by
      rw [Elliptic.nondivOperator,
        ← principalValue_eq_negative_trace (coefficient := fun _ => matrix)
          ((hfunction point (hsubset hpoint)).of_le (by simp))]
      simpa using hequation point (hsubset hpoint))
  simp only [zero_pow two_ne_zero, integral_zero, mul_zero, add_zero, zero_add] at hlocal
  rw [hsupport] at hlocal
  have hfunctionContinuous : ContinuousOn function (closedBall (0 : SpatialPoint) 2) :=
    fun point hpoint => (hfunction point hpoint).continuousAt.continuousWithinAt
  have hvalueRestriction : (∫ point in closedBall (0 : SpatialPoint) (7 / 4), function point ^ 2) ≤
      ∫ point in closedBall (0 : SpatialPoint) 2, function point ^ 2 :=
    setIntegral_mono_set ((hfunctionContinuous.pow 2).integrableOn_compact (isCompact_closedBall _ _))
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun point hpoint =>
        closedBall_subset_closedBall (by norm_num : (7 / 4 : ℝ) ≤ 2) hpoint)
  have htotal := add_le_add
    (mul_le_mul_of_nonneg_left hgradientEstimate (by positivity : 0 ≤ 5184 * matrixBound ^ 2 * cutoffBound ^ 2))
    (mul_le_mul_of_nonneg_left hvalueRestriction (by positivity : 0 ≤ 1296 * matrixBound ^ 2 * cutoffBound ^ 2))
  dsimp [hessianConstant]
  nlinarith only [hlocal, htotal]

theorem exists_uniform_constant_harmonic_holder
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ constant : ℝ≥0, ∀ (matrix : CovariantTensor) (function : SpatialPoint → ℝ),
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        ⟪Elliptic.matrixCLM matrix vector, vector⟫) →
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      (∀ row column, |matrix row column| ≤ matrixBound) →
      (∀ row column, |matrix row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        principalValue (fun _ => matrix) function point = 0) →
      ∀ size : ℝ≥0,
      (∫ point in closedBall (0 : SpatialPoint) 2, function point ^ 2) ≤ (size : ℝ) ^ 2 →
      HolderOnWith (constant * size) (1 / 2 : ℝ≥0) function (ball (0 : SpatialPoint) (1 / 2)) := by
  obtain ⟨gradientConstant, hgradientConstant, hessianConstant, hhessianConstant, henergy⟩ :=
    exists_uniform_constant_harmonic_hessian_energy ellipticity matrixBound hellipticity hmatrixBound
  obtain ⟨embeddingConstant, hembedding⟩ := exists_uniform_holder_on_ball_of_second_weak_derivatives
    (0 : SpatialPoint) (radius := 1 / 2) (outerRadius := 1) (by norm_num) (by norm_num)
  let energyConstant : ℝ≥0 := ⟨Real.sqrt (1 + gradientConstant + hessianConstant), Real.sqrt_nonneg _⟩
  refine ⟨embeddingConstant * energyConstant, ?_⟩
  intro matrix function hcoercive hoperator hentries hclose hfunction hequation size hsize
  obtain ⟨hgradient, hhessian⟩ := henergy matrix function hcoercive hoperator hentries hclose hfunction hequation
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
    intro column _
    intro point hpoint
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
