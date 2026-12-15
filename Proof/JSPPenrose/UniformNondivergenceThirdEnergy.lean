module

public import JSPPenrose.UniformNondivergenceH2
public import JSPPenrose.DifferentiatedNondivergenceSource

/-!
Uniform third-derivative energy from the differentiated nondivergence
equation and the fixed compact Laplacian estimate. Every constant is
chosen before the coefficient field and scalar.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

private def thirdCutoff : ContDiffBump (0 : SpatialPoint) where
  rIn := 9 / 8
  rOut := 3 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem differentiatedSource_continuousOn
    (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
    (function source : SpatialPoint → ℝ) (region : Set SpatialPoint)
    (hcoefficient : ∀ point ∈ region, ContDiffAt ℝ 1 coefficient point)
    (hdrift : ∀ point ∈ region, ContDiffAt ℝ 1 drift point)
    (hfunction : ∀ point ∈ region, ContDiffAt ℝ 2 function point)
    (hsource : ∀ point ∈ region, ContDiffAt ℝ 1 source point) (direction : SpatialIndex) :
    ContinuousOn (differentiatedSource coefficient drift function source direction) region := by
  have hsourceFirst : ContinuousOn (partialD direction source) region :=
    fun point hpoint => ((hsource point hpoint).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const |>.continuousWithinAt
  have hcoefficientFirst (row column : SpatialIndex) : ContinuousOn
      (partialD direction (fun other => coefficient other row column)) region :=
    fun point hpoint => ((((tensorEntryMap row column).contDiff.contDiffAt.comp point
      (hcoefficient point hpoint)).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have hfunctionSecond (row column : SpatialIndex) : ContinuousOn
      (partialD row (partialD column function)) region := by
    intro point hpoint
    have hfirst : ContDiffAt ℝ 1 (partialD column function) point :=
      ((hfunction point hpoint).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact (hfirst.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const |>.continuousWithinAt
  have hfunctionFirst : ContinuousOn (fderiv ℝ function) region :=
    fun point hpoint => ((hfunction point hpoint).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hdriftFirst : ContinuousOn (fun point => fderiv ℝ drift point (spatialDirection direction)) region :=
    fun point hpoint => ((hdrift point hpoint).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const |>.continuousWithinAt
  exact (hsourceFirst.add (continuousOn_finsetSum Finset.univ fun row _ =>
    continuousOn_finsetSum Finset.univ fun column _ => (hcoefficientFirst row column).mul
      (hfunctionSecond row column))).sub (hfunctionFirst.clm_apply hdriftFirst)

theorem exists_uniform_third_energy
    (ellipticity bound sourceHessian sourceGradient sourceConstant : ℝ)
    (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound)
    (hsourceHessian : 0 ≤ sourceHessian) (hsourceGradient : 0 ≤ sourceGradient)
    (hsourceConstant : 0 ≤ sourceConstant) :
    ∃ gradientEnergy ≥ (0 : ℝ), ∃ hessianEnergy ≥ (0 : ℝ), ∃ thirdEnergy ≥ (0 : ℝ),
      ∀ (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
        (function source : SpatialPoint → ℝ),
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ 1 coefficient point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ 1 drift point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ 1 source point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ∀ vector : SpatialPoint,
        ellipticity * ‖vector‖ ^ 2 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖fderiv ℝ coefficient point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖drift point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        |source point| ≤ bound * ‖gradient function point‖ + bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, |function point| ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ∀ row column,
        |coefficient point row column| ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ∀ row column,
        |coefficient point row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, Elliptic.nondivOperator
        (fun other => Elliptic.matrixCLM (coefficient other)) drift (fun _ => 0)
          function point = source point) →
      (∀ direction : SpatialIndex, ∀ point ∈ closedBall (0 : SpatialPoint) (3 / 2),
        (differentiatedSource coefficient drift function source direction point) ^ 2 ≤
          sourceHessian * hessianSquare function point +
            sourceGradient * ‖gradient function point‖ ^ 2 + sourceConstant) →
      (∫ point in closedBall (0 : SpatialPoint) (7 / 4), ‖gradient function point‖ ^ 2) ≤ gradientEnergy ∧
      (∫ point in closedBall (0 : SpatialPoint) (3 / 2), hessianSquare function point) ≤ hessianEnergy ∧
      ∀ direction : SpatialIndex,
        (∫ point in closedBall (0 : SpatialPoint) 1,
          hessianSquare (partialD direction function) point) ≤ thirdEnergy := by
  obtain ⟨gradientEnergy, hgradientEnergy, hessianEnergy, hhessianEnergy, hsecondEstimate⟩ :=
    exists_uniform_hessian_bound ellipticity bound hellipticity hbound
  obtain ⟨cutoffBound, hcutoffBound, hcutoffDerivatives⟩ :=
    thirdCutoff.hasCompactSupport.exists_bound_iteratedFDeriv thirdCutoff.contDiff 2
  let volumeBound := volume.real (closedBall (0 : SpatialPoint) (3 / 2))
  let differentiatedEnergy := sourceHessian * hessianEnergy + sourceGradient * gradientEnergy +
    sourceConstant * volumeBound
  let thirdEnergy := 16 * cutoffBound ^ 2 * differentiatedEnergy +
    (16 * cutoffBound ^ 2 * bound ^ 2 + 5184 * bound ^ 2 * cutoffBound ^ 2) * hessianEnergy +
    1296 * bound ^ 2 * cutoffBound ^ 2 * gradientEnergy
  have hdifferentiatedEnergy : 0 ≤ differentiatedEnergy := by
    dsimp [differentiatedEnergy, volumeBound]
    positivity
  refine ⟨gradientEnergy, hgradientEnergy, hessianEnergy, hhessianEnergy,
    thirdEnergy, by dsimp [thirdEnergy]; positivity, ?_⟩
  intro coefficient drift function source hcoefficient hdrift hfunction hsource hcoercive hflux
    hcoefficientDerivative hdriftBound hsourceBound hvalue hentries hclose hequation hdifferentiatedBound
  have hdriftContinuous : ContinuousOn drift (closedBall (0 : SpatialPoint) 2) :=
    fun point hpoint => (hdrift point hpoint).continuousAt.continuousWithinAt
  have hsourceContinuous : ContinuousOn source (closedBall (0 : SpatialPoint) 2) :=
    fun point hpoint => (hsource point hpoint).continuousAt.continuousWithinAt
  obtain ⟨hgradient, hhessian⟩ := hsecondEstimate coefficient drift function source hcoefficient
    hdriftContinuous hfunction hsourceContinuous hcoercive hflux hcoefficientDerivative hdriftBound
    hsourceBound hvalue hentries hclose hequation
  refine ⟨hgradient, hhessian, ?_⟩
  intro direction
  have hsupport : tsupport thirdCutoff = closedBall (0 : SpatialPoint) (3 / 2) := thirdCutoff.tsupport_eq
  have hsubset : tsupport thirdCutoff ⊆ closedBall (0 : SpatialPoint) 2 := by
    rw [hsupport]
    exact closedBall_subset_closedBall (by norm_num)
  have hfunctionFirst : ∀ point ∈ closedBall (0 : SpatialPoint) 2,
      ContDiffAt ℝ (⊤ : ℕ∞) (partialD direction function) point := by
    intro point hpoint
    exact ((hfunction point hpoint).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
  have hfunctionSecond (row column : SpatialIndex) : ContinuousOn
      (partialD row (partialD column function)) (closedBall (0 : SpatialPoint) (3 / 2)) := by
    intro point hpoint
    have hsmooth := hfunction point (closedBall_subset_closedBall (by norm_num) hpoint)
    have hfirst : ContDiffAt ℝ (⊤ : ℕ∞) (partialD column function) point :=
      (hsmooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
    have hsecond : ContDiffAt ℝ (⊤ : ℕ∞) (partialD row (partialD column function)) point :=
      (hfirst.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
    exact hsecond.continuousAt.continuousWithinAt
  have hhessianIntegrable : IntegrableOn (hessianSquare function)
      (closedBall (0 : SpatialPoint) (3 / 2)) :=
    (continuousOn_finsetSum Finset.univ fun row _ => continuousOn_finsetSum Finset.univ fun column _ =>
      (hfunctionSecond row column).pow 2).integrableOn_compact (isCompact_closedBall _ _)
  have hgradientContinuous : ContinuousOn (gradient function) (closedBall (0 : SpatialPoint) (7 / 4)) :=
    fun point hpoint => (coordinate_gradient_contDiffAt_one
      ((hfunction point (closedBall_subset_closedBall (by norm_num) hpoint)).of_le (by simp))).continuousAt.continuousWithinAt
  have hgradientIntegrable : IntegrableOn (fun point => ‖gradient function point‖ ^ 2)
      (closedBall (0 : SpatialPoint) (7 / 4)) volume :=
    (hgradientContinuous.norm.pow 2).integrableOn_compact (μ := volume) (isCompact_closedBall _ _)
  have hgradientSmaller : (∫ point in closedBall (0 : SpatialPoint) (3 / 2), ‖gradient function point‖ ^ 2) ≤
      gradientEnergy := by
    apply le_trans (setIntegral_mono_set hgradientIntegrable
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun point hpoint =>
        closedBall_subset_closedBall (by norm_num) hpoint)) hgradient
  have hsourceDifferentiated := differentiatedSource_continuousOn coefficient drift function source
    (closedBall (0 : SpatialPoint) (3 / 2))
    (fun point hpoint => hcoefficient point (closedBall_subset_closedBall (by norm_num) hpoint))
    (fun point hpoint => hdrift point (closedBall_subset_closedBall (by norm_num) hpoint))
    (fun point hpoint => (hfunction point (closedBall_subset_closedBall (by norm_num) hpoint)).of_le (by simp))
    (fun point hpoint => hsource point (closedBall_subset_closedBall (by norm_num) hpoint)) direction
  have hsourceIntegrable := (hsourceDifferentiated.pow 2).integrableOn_compact
    (μ := volume) (isCompact_closedBall _ _)
  have hconstantIntegrable : IntegrableOn (fun _ : SpatialPoint => sourceConstant)
      (closedBall (0 : SpatialPoint) (3 / 2)) :=
    continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)
  have hsourceEnergy : (∫ point in tsupport thirdCutoff,
      (differentiatedSource coefficient drift function source direction point) ^ 2) ≤ differentiatedEnergy := by
    rw [hsupport]
    have hestimate := setIntegral_mono_on hsourceIntegrable
      (((hhessianIntegrable.const_mul sourceHessian).add
        ((hgradientIntegrable.mono_set (closedBall_subset_closedBall (by norm_num))).const_mul sourceGradient)).add
        hconstantIntegrable) isClosed_closedBall.measurableSet (hdifferentiatedBound direction)
    change (∫ point in closedBall (0 : SpatialPoint) (3 / 2),
      (differentiatedSource coefficient drift function source direction point) ^ 2) ≤
      ∫ point in closedBall (0 : SpatialPoint) (3 / 2),
        (((fun point => sourceHessian * hessianSquare function point) +
          (fun point => sourceGradient * ‖gradient function point‖ ^ 2)) +
          (fun _point : SpatialPoint => sourceConstant) : SpatialPoint → ℝ) point at hestimate
    rw [integral_add' ((hhessianIntegrable.const_mul _).add
      ((hgradientIntegrable.mono_set (closedBall_subset_closedBall (by norm_num))).const_mul _)) hconstantIntegrable,
      integral_add' (hhessianIntegrable.const_mul _)
        ((hgradientIntegrable.mono_set (closedBall_subset_closedBall (by norm_num))).const_mul _),
      integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul,
      mul_comm (volume.real (closedBall (0 : SpatialPoint) (3 / 2)))] at hestimate
    apply hestimate.trans
    dsimp [differentiatedEnergy, volumeBound]
    exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left hhessian hsourceHessian)
      (mul_le_mul_of_nonneg_left hgradientSmaller hsourceGradient)) _
  have hqGradientContinuous : ContinuousOn (gradient (partialD direction function))
      (closedBall (0 : SpatialPoint) (3 / 2)) :=
    fun point hpoint => (coordinate_gradient_contDiffAt_one
      ((hfunctionFirst point (closedBall_subset_closedBall (by norm_num) hpoint)).of_le (by simp))).continuousAt.continuousWithinAt
  have hqValueContinuous : ContinuousOn (partialD direction function) (closedBall (0 : SpatialPoint) (3 / 2)) :=
    fun point hpoint => (hfunctionFirst point (closedBall_subset_closedBall (by norm_num) hpoint)).continuousAt.continuousWithinAt
  have hqGradient : (∫ point in tsupport thirdCutoff, ‖gradient (partialD direction function) point‖ ^ 2) ≤
      hessianEnergy := by
    rw [hsupport]
    exact (setIntegral_mono_on ((hqGradientContinuous.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _))
      hhessianIntegrable isClosed_closedBall.measurableSet
      (fun point _ => partial_gradient_sq_le_hessianSquare function direction point)).trans hhessian
  have hqValue : (∫ point in tsupport thirdCutoff, (partialD direction function point) ^ 2) ≤ gradientEnergy := by
    rw [hsupport]
    exact (setIntegral_mono_on ((hqValueContinuous.pow 2).integrableOn_compact (isCompact_closedBall _ _))
      (hgradientIntegrable.mono_set (closedBall_subset_closedBall (by norm_num))) isClosed_closedBall.measurableSet
      (fun point _ => partial_sq_le_gradient_sq function direction point)).trans hgradientSmaller
  have hqEquation (point : SpatialPoint) (hpoint : point ∈ tsupport thirdCutoff) :
      Elliptic.nondivOperator (fun other => Elliptic.matrixCLM (coefficient other)) drift (fun _ => 0)
        (partialD direction function) point = differentiatedSource coefficient drift function source direction point := by
    have hpointOpen : point ∈ ball (0 : SpatialPoint) 2 :=
      closedBall_subset_ball (by norm_num : (3 / 2 : ℝ) < 2)
        (by simpa only [hsupport] using hpoint)
    apply differentiated_nondivergence_equation coefficient drift function source
      (hcoefficient point (hsubset hpoint)) (hdrift point (hsubset hpoint))
      ((hfunction point (hsubset hpoint)).of_le (by simp)) _ direction
    filter_upwards [isOpen_ball.mem_nhds hpointOpen] with other hother
    exact hequation other (ball_subset_closedBall hother)
  have hcutoffValue (point : SpatialPoint) : |thirdCutoff point| ≤ cutoffBound := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hcutoffDerivatives 0 (by norm_num) point
  have hcutoffFirst (point : SpatialPoint) (row : SpatialIndex) :
      |partialD row thirdCutoff point| ≤ cutoffBound := by
    have hfirst : ‖fderiv ℝ thirdCutoff point‖ ≤ cutoffBound := by
      simpa only [norm_iteratedFDeriv_one] using hcutoffDerivatives 1 (by norm_num) point
    simpa only [← partialD_eq_partialDerivative, Real.norm_eq_abs] using
      (norm_partialDerivative_le thirdCutoff point row).trans hfirst
  have hcutoffSecond (point : SpatialPoint) (row column : SpatialIndex) :
      |partialD row (partialD column thirdCutoff) point| ≤ cutoffBound := by
    have hcutoffAt : ContDiffAt ℝ 2 (thirdCutoff : SpatialPoint → ℝ) point :=
      thirdCutoff.contDiffAt
    simpa only [← partialD_eq_partialDerivative, Real.norm_eq_abs] using
      (norm_secondPartialDerivative_le hcutoffAt row column).trans
        (hcutoffDerivatives 2 le_rfl point)
  have hlocal := local_hessian_energy_bound coefficient drift thirdCutoff (partialD direction function)
    (differentiatedSource coefficient drift function source direction) thirdCutoff.contDiff thirdCutoff.hasCompactSupport
    (fun point hpoint => hfunctionFirst point (hsubset hpoint))
    (fun point hpoint => (hcoefficient point (hsubset hpoint)).continuousAt.continuousWithinAt)
    (by simpa only [hsupport] using hsourceDifferentiated)
    (closedBall (0 : SpatialPoint) 1) isClosed_closedBall.measurableSet
    (fun point hpoint => thirdCutoff.eventuallyEq_one_of_mem_ball
      (closedBall_subset_ball (by norm_num : (1 : ℝ) < 9 / 8) hpoint))
    bound cutoffBound cutoffBound cutoffBound bound hbound hcutoffBound hcutoffBound hcutoffBound hbound
    (fun point hpoint => hclose point (hsubset hpoint))
    (fun point hpoint => hentries point (hsubset hpoint)) hcutoffValue hcutoffFirst hcutoffSecond
    (fun point hpoint => hdriftBound point (hsubset hpoint)) hqEquation
  exact hlocal.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hsourceEnergy (by positivity))
      (mul_le_mul_of_nonneg_left hqGradient (by positivity)))
    (mul_le_mul_of_nonneg_left hqValue (by positivity)))

end

end JSPPenrose.CompactFlatHessian
