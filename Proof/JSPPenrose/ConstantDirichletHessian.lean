module

public import JSPPenrose.ConstantDirichletSmoothness
public import JSPPenrose.ConstantDirichletClassical
public import JSPPenrose.UniformNondivergenceH2

/-!
The smooth representative of the actual constant-coefficient Dirichlet
solution has a local Hessian bound controlled by the original L2 datum.
The constant is chosen before the matrix and datum. Smoothness of the
datum is used only to obtain a classical representative.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem integral_square_le_class_norm
    {outer inner : Set SpatialPoint} (hsubset : inner ⊆ outer)
    (function : SpatialPoint → ℝ) (value : L2D outer)
    (hequal : function =ᵐ[volume.restrict inner] (value : SpatialPoint → ℝ)) :
    (∫ point in inner, function point ^ 2) ≤ ‖value‖ ^ 2 := by
  rw [L2.norm_sq_eq_integral_sq]
  rw [integral_congr_ae (hequal.mono fun point hpoint => congrArg (fun x : ℝ => x ^ 2) hpoint)]
  exact setIntegral_mono_set (L2.integrable_sq value)
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hpoint => hsubset hpoint)

theorem integral_gradient_square_le_class_norm
    {outer inner : Set SpatialPoint} (hsubset : inner ⊆ outer)
    (function : SpatialPoint → ℝ) (gradientClass : SpatialIndex → L2D outer)
    (hequal : ∀ index, partialD index function =ᵐ[volume.restrict inner]
      (gradientClass index : SpatialPoint → ℝ)) :
    (∫ point in inner, ‖gradient function point‖ ^ 2) ≤
      ∑ index : SpatialIndex, ‖gradientClass index‖ ^ 2 := by
  have hintegrable (index : SpatialIndex) :
      IntegrableOn (fun point => partialD index function point ^ 2) inner := by
    have hclass : IntegrableOn
        (fun point => (gradientClass index : SpatialPoint → ℝ) point ^ 2) outer :=
      L2.integrable_sq (gradientClass index)
    exact Integrable.congr (hclass.mono_set hsubset)
      ((hequal index).symm.mono fun point hpoint => congrArg (fun x : ℝ => x ^ 2) hpoint)
  have hpoint : (fun point => ‖gradient function point‖ ^ 2) =
      fun point => ∑ index : SpatialIndex, partialD index function point ^ 2 := by
    funext point
    exact gradient_norm_sq_eq_sum function point
  rw [hpoint, integral_finsetSum _ (fun index _ => hintegrable index)]
  exact Finset.sum_le_sum fun index _ =>
    integral_square_le_class_norm hsubset (partialD index function) (gradientClass index) (hequal index)

private def comparisonCutoff : ContDiffBump (0 : SpatialPoint) where
  rIn := 1 / 1024
  rOut := 1 / 512
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem exists_uniform_constant_dirichlet_hessian
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ constant ≥ (0 : ℝ), ∀ (matrix : CovariantTensor) (source : SpatialPoint → ℝ),
      (∀ row column, |matrix row column| ≤ matrixBound) →
      (∀ row column, |matrix row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        ⟪Elliptic.matrixCLM matrix vector, vector⟫) →
      (Elliptic.matrixCLM matrix : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) source point) →
      ∃ representative : SpatialPoint → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) representative (ball (0 : SpatialPoint) (1 / 256)) ∧
        (∀ point ∈ ball (0 : SpatialPoint) (1 / 256),
          principalValue (fun _ => matrix) representative point = source point) ∧
        (∫ point in closedBall (0 : SpatialPoint) (1 / 2048), hessianSquare representative point) ≤
          constant * (∫ point in ball (0 : SpatialPoint) 2, source point ^ 2) := by
  obtain ⟨cutoffBound, hcutoffBound, hcutoffDerivatives⟩ :=
    comparisonCutoff.hasCompactSupport.exists_bound_iteratedFDeriv comparisonCutoff.contDiff 2
  let valueConstant : ℝ := (8 / 3) / ellipticity
  let gradientConstant : ℝ := (8 / 3) / ellipticity ^ 2
  let constant : ℝ := 16 * cutoffBound ^ 2 +
    5184 * matrixBound ^ 2 * cutoffBound ^ 2 * gradientConstant +
    1296 * matrixBound ^ 2 * cutoffBound ^ 2 * valueConstant ^ 2
  refine ⟨constant, by dsimp [constant, gradientConstant]; positivity, ?_⟩
  intro matrix source hentries hclose hcoercive hsymmetric hsource
  let sourceMem : MemLp source 2 (volume.restrict (ball (0 : SpatialPoint) 2)) :=
    memLp_two_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall _ _)
      ball_subset_closedBall (fun point hpoint => (hsource point hpoint).continuousAt.continuousWithinAt)
  obtain ⟨function, representative, _hsolution, hvalue, hgradient, hsmooth,
      hrepresentative, hweak, hgradientRepresentative⟩ :=
    exists_smooth_constant_dirichlet_representative matrix ellipticity matrixBound
      hellipticity hmatrixBound hentries hcoercive hsymmetric (0 : SpatialPoint)
      (radius := 2) (by norm_num) source hsource
  have hsmooth' : ContDiffOn ℝ (⊤ : ℕ∞) representative (ball (0 : SpatialPoint) (1 / 256)) := by
    convert hsmooth using 1 <;> norm_num
  have hweak' : LocalWeakSol (ball (0 : SpatialPoint) (1 / 128))
      (fun _ => matrix) (fun _ _ => 0) (fun _ => 0)
      source representative (fun index => partialD index representative) := by
    convert hweak using 1 <;> norm_num
  have hrepresentative' : representative =ᵐ[volume.restrict (ball (0 : SpatialPoint) (1 / 128))]
      ((function : H1amb (ball (0 : SpatialPoint) 2)) 0 : SpatialPoint → ℝ) := by
    convert hrepresentative using 1 <;> norm_num
  have hgradientRepresentative' (index : SpatialIndex) :
      partialD index representative =ᵐ[volume.restrict (ball (0 : SpatialPoint) (1 / 128))]
        ((function : H1amb (ball (0 : SpatialPoint) 2)) index.succ : SpatialPoint → ℝ) := by
    convert hgradientRepresentative index using 1 <;> norm_num
  have hsmallWeak : LocalWeakSol (ball (0 : SpatialPoint) (1 / 256))
      (fun _ => matrix) (fun _ _ => 0) (fun _ => 0)
      source representative (fun index => partialD index representative) :=
    WeakComparison.localWeakSol_restrict
      (operator := constantOperator matrix ellipticity matrixBound hellipticity hmatrixBound hentries hcoercive)
      (ball_subset_ball (by norm_num)) hweak'
  have hequation := constant_principal_equation_of_localWeakSol isOpen_ball matrix hsymmetric
    representative source (hsmooth'.of_le (by simp))
    (fun point hpoint => (hsource point
      (ball_subset_closedBall (ball_subset_ball (by norm_num) hpoint))).continuousAt.continuousWithinAt)
    hsmallWeak
  refine ⟨representative, hsmooth', hequation, ?_⟩
  have hsupport : tsupport comparisonCutoff ⊆ ball (0 : SpatialPoint) (1 / 256) := by
    rw [comparisonCutoff.tsupport_eq]
    exact closedBall_subset_ball (by norm_num [comparisonCutoff])
  have hsupportClass : tsupport comparisonCutoff ⊆ ball (0 : SpatialPoint) (1 / 128) :=
    hsupport.trans (ball_subset_ball (by norm_num))
  have hsupportOuter : tsupport comparisonCutoff ⊆ ball (0 : SpatialPoint) 2 :=
    hsupport.trans (ball_subset_ball (by norm_num))
  have hcutoffValue (point : SpatialPoint) : |comparisonCutoff point| ≤ cutoffBound := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hcutoffDerivatives 0 (by norm_num) point
  have hcutoffFirst (point : SpatialPoint) (row : SpatialIndex) :
      |partialD row comparisonCutoff point| ≤ cutoffBound := by
    have hfirst : ‖fderiv ℝ comparisonCutoff point‖ ≤ cutoffBound := by
      simpa only [norm_iteratedFDeriv_one] using hcutoffDerivatives 1 (by norm_num) point
    simpa only [← partialD_eq_partialDerivative, Real.norm_eq_abs] using
      (norm_partialDerivative_le comparisonCutoff point row).trans hfirst
  have hcutoffSecond (point : SpatialPoint) (row column : SpatialIndex) :
      |partialD row (partialD column comparisonCutoff) point| ≤ cutoffBound := by
    have hcutoffAt : ContDiffAt ℝ 2 (comparisonCutoff : SpatialPoint → ℝ) point :=
      comparisonCutoff.contDiffAt
    simpa only [← partialD_eq_partialDerivative, Real.norm_eq_abs] using
      (norm_secondPartialDerivative_le hcutoffAt row column).trans
        (hcutoffDerivatives 2 le_rfl point)
  have hlocal := local_hessian_energy_bound (fun _ => matrix) (fun _ => 0)
    comparisonCutoff representative source comparisonCutoff.contDiff comparisonCutoff.hasCompactSupport
    (fun point hpoint => hsmooth'.contDiffAt (isOpen_ball.mem_nhds (hsupport hpoint)))
    continuousOn_const
    (fun point hpoint => (hsource point (ball_subset_closedBall (hsupportOuter hpoint))).continuousAt.continuousWithinAt)
    (closedBall (0 : SpatialPoint) (1 / 2048)) isClosed_closedBall.measurableSet
    (fun point hpoint => comparisonCutoff.eventuallyEq_one_of_mem_ball
      (closedBall_subset_ball (by norm_num [comparisonCutoff]) hpoint))
    matrixBound cutoffBound cutoffBound cutoffBound 0 hmatrixBound hcutoffBound hcutoffBound hcutoffBound le_rfl
    (fun _ _ => hclose) (fun _ _ => hentries) hcutoffValue hcutoffFirst hcutoffSecond
    (by intro _ _; simp) (fun point hpoint => by
      rw [Elliptic.nondivOperator, ← principalValue_eq_negative_trace
        (coefficient := fun _ => matrix)
        ((hsmooth'.contDiffAt (isOpen_ball.mem_nhds (hsupport hpoint))).of_le (by simp))]
      simpa using hequation point (hsupport hpoint))
  simp only [zero_pow two_ne_zero, mul_zero, zero_add] at hlocal
  have hsourceEnergy : (∫ point in tsupport comparisonCutoff, source point ^ 2) ≤
      ‖sourceMem.toLp source‖ ^ 2 :=
    integral_square_le_class_norm hsupportOuter source (sourceMem.toLp source)
      (ae_restrict_of_ae_restrict_of_subset hsupportOuter sourceMem.coeFn_toLp.symm)
  have hvalueEnergy : (∫ point in tsupport comparisonCutoff, representative point ^ 2) ≤
      ‖(function : H1amb (ball (0 : SpatialPoint) 2)) 0‖ ^ 2 :=
    integral_square_le_class_norm hsupportOuter representative
      ((function : H1amb (ball (0 : SpatialPoint) 2)) 0)
      (ae_restrict_of_ae_restrict_of_subset hsupportClass hrepresentative')
  have hgradientEnergy : (∫ point in tsupport comparisonCutoff, ‖gradient representative point‖ ^ 2) ≤
      ∑ index : SpatialIndex, ‖(function : H1amb (ball (0 : SpatialPoint) 2)) index.succ‖ ^ 2 :=
    integral_gradient_square_le_class_norm hsupportOuter representative
      (fun index => (function : H1amb (ball (0 : SpatialPoint) 2)) index.succ)
      (fun index => ae_restrict_of_ae_restrict_of_subset hsupportClass (hgradientRepresentative' index))
  have hvalueBound : ‖(function : H1amb (ball (0 : SpatialPoint) 2)) 0‖ ≤
      valueConstant * ‖sourceMem.toLp source‖ := by
    convert hvalue using 1 <;> norm_num [valueConstant]
  have hgradientBound : (∑ index : SpatialIndex,
      ‖(function : H1amb (ball (0 : SpatialPoint) 2)) index.succ‖ ^ 2) ≤
      gradientConstant * ‖sourceMem.toLp source‖ ^ 2 := by
    convert hgradient using 1 <;> norm_num [gradientConstant]
  have hvalueSquare : ‖(function : H1amb (ball (0 : SpatialPoint) 2)) 0‖ ^ 2 ≤
      valueConstant ^ 2 * ‖sourceMem.toLp source‖ ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (by dsimp [valueConstant]; positivity)).mpr hvalueBound
    simpa only [mul_pow] using h
  have htotal := add_le_add
    (add_le_add
      (mul_le_mul_of_nonneg_left hsourceEnergy (by positivity : 0 ≤ 16 * cutoffBound ^ 2))
      (mul_le_mul_of_nonneg_left (hgradientEnergy.trans hgradientBound)
        (by positivity : 0 ≤ 5184 * matrixBound ^ 2 * cutoffBound ^ 2)))
    (mul_le_mul_of_nonneg_left (hvalueEnergy.trans hvalueSquare)
      (by positivity : 0 ≤ 1296 * matrixBound ^ 2 * cutoffBound ^ 2))
  have hfinal := hlocal.trans htotal
  rw [lp_norm_sq_eq_integral_sq sourceMem] at hfinal
  dsimp [constant]
  nlinarith only [hfinal]

end

end JSPPenrose.CompactFlatHessian
