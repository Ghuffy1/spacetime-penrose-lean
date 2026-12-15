module

public import JSPPenrose.ConstantHarmonicHessianHolder
public import Mathlib.Tactic.Ring

/-!
A smooth homogeneous constant-matrix comparison has gradient excess
decay. The outer reference vector is arbitrary, so subtracting a mean
gradient is allowed when the estimate is used in an H1 comparison.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff RealInnerProductSpace NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity

def gradientExcessSquare (function : SpatialPoint → ℝ) (reference : SpatialPoint)
    (point : SpatialPoint) : ℝ := ‖gradient function point - reference‖ ^ 2

theorem gradientExcessSquare_eq_sum (function : SpatialPoint → ℝ) (reference point : SpatialPoint) :
    gradientExcessSquare function reference point =
      ∑ index : SpatialIndex, (partialD index function point - reference index) ^ 2 := by
  rw [gradientExcessSquare, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply, gradient_coordinate_apply, partialD_eq_partialDerivative]

theorem gradientExcessSquare_continuousOn (function : SpatialPoint → ℝ)
    (reference : SpatialPoint) (region : Set SpatialPoint)
    (hsmooth : ∀ point ∈ region, ContDiffAt ℝ (⊤ : ℕ∞) function point) :
    ContinuousOn (gradientExcessSquare function reference) region := by
  apply ContinuousOn.pow
  apply ContinuousOn.norm
  apply ContinuousOn.sub _ continuousOn_const
  exact fun point hpoint =>
    (coordinate_gradient_contDiffAt_one ((hsmooth point hpoint).of_le (by simp))).continuousAt.continuousWithinAt

theorem exists_uniform_constant_gradient_oscillation
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ constant ≥ (0 : ℝ), ∀ (matrix : CovariantTensor) (function : SpatialPoint → ℝ),
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        inner ℝ (Elliptic.matrixCLM matrix vector) vector) →
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      (∀ row column, |matrix row column| ≤ matrixBound) →
      (∀ row column, |matrix row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        principalValue (fun _ => matrix) function point = 0) →
      ∀ (reference : SpatialPoint) {radius : ℝ}, 0 ≤ radius → radius < 1 / 2 →
      (∫ point in closedBall (0 : SpatialPoint) radius,
        gradientExcessSquare function (gradient function 0) point) ≤
        constant * radius * volume.real (closedBall (0 : SpatialPoint) radius) *
          (∫ point in closedBall (0 : SpatialPoint) 2, gradientExcessSquare function reference point) := by
  obtain ⟨holderConstant, hholder⟩ :=
    exists_uniform_constant_harmonic_holder ellipticity matrixBound hellipticity hmatrixBound
  refine ⟨3 * (holderConstant : ℝ) ^ 2, by positivity, ?_⟩
  intro matrix function hcoercive hoperator hentries hclose hsmooth hequation reference radius hradius hsmall
  let outer := closedBall (0 : SpatialPoint) 2
  let energy := ∫ point in outer, gradientExcessSquare function reference point
  have henergy : 0 ≤ energy := integral_nonneg fun point => sq_nonneg _
  let size : ℝ≥0 := NNReal.mk (Real.sqrt energy) (Real.sqrt_nonneg _)
  have hsize : (size : ℝ) ^ 2 = energy := Real.sq_sqrt henergy
  have hfirstSmooth (index : SpatialIndex) (point : SpatialPoint) (hpoint : point ∈ outer) :
      ContDiffAt ℝ (⊤ : ℕ∞) (partialD index function) point :=
    ((hsmooth point hpoint).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
  have hsmoothOpen : ContDiffOn ℝ (⊤ : ℕ∞) function (ball (0 : SpatialPoint) 2) :=
    fun point hpoint => (hsmooth point (ball_subset_closedBall hpoint)).contDiffWithinAt
  have hfirstEquation (index : SpatialIndex) : ∀ point ∈ ball (0 : SpatialPoint) 2,
      principalValue (fun _ => matrix) (partialD index function) point = 0 :=
    constant_principal_partial_harmonic matrix function 0 isOpen_ball hsmoothOpen
      (fun point hpoint => hequation point (ball_subset_closedBall hpoint)) index
  have hexcessContinuous : ContinuousOn (gradientExcessSquare function reference) outer :=
    gradientExcessSquare_continuousOn function reference outer hsmooth
  have hcomponent (index : SpatialIndex) :
      HolderOnWith (holderConstant * size) (1 / 2 : ℝ≥0)
        (fun point => partialD index function point - reference index) (ball (0 : SpatialPoint) (1 / 2)) := by
    let component := fun point => partialD index function point - reference index
    have hcomponentSmooth (point : SpatialPoint) (hpoint : point ∈ outer) :
        ContDiffAt ℝ (⊤ : ℕ∞) component point :=
      (hfirstSmooth index point hpoint).sub contDiffAt_const
    have hprincipalContinuous : ContinuousOn (principalValue (fun _ => matrix) component) outer := by
      apply ContinuousOn.neg
      apply continuousOn_finsetSum Finset.univ
      intro row _
      apply continuousOn_finsetSum Finset.univ
      intro column _
      apply continuousOn_const.mul
      intro point hpoint
      have hfirst : ContDiffAt ℝ (⊤ : ℕ∞) (partialD column component) point :=
        ((hcomponentSmooth point hpoint).fderiv_right
          (m := (⊤ : ℕ∞)) (by simp)).clm_apply
            (contDiffAt_const (c := EuclideanSpace.single column (1 : ℝ)))
      exact (((hfirst.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
        (contDiffAt_const (c := EuclideanSpace.single row (1 : ℝ)))).continuousAt).continuousWithinAt
    have hcomponentEquationOpen : ∀ point ∈ ball (0 : SpatialPoint) 2,
        principalValue (fun _ => matrix) component point = 0 := by
      intro point hpoint
      rw [show component = (fun point => partialD index function point - reference index) from rfl,
        principalValue_sub_constant]
      exact hfirstEquation index point hpoint
    have hcomponentEquation : ∀ point ∈ outer, principalValue (fun _ => matrix) component point = 0 :=
      Set.EqOn.of_subset_closure hcomponentEquationOpen hprincipalContinuous continuousOn_const
        ball_subset_closedBall (by
          rw [closure_ball (0 : SpatialPoint) (show (2 : ℝ) ≠ 0 by norm_num)]
          )
    have hcomponentContinuous : ContinuousOn component outer :=
      fun point hpoint => (hcomponentSmooth point hpoint).continuousAt.continuousWithinAt
    have hcomponentIntegral : (∫ point in outer, component point ^ 2) ≤ energy := by
      apply setIntegral_mono_on
        ((hcomponentContinuous.pow 2).integrableOn_compact (isCompact_closedBall _ _))
        (hexcessContinuous.integrableOn_compact (isCompact_closedBall _ _)) isClosed_closedBall.measurableSet
      intro point _
      rw [gradientExcessSquare_eq_sum]
      change (partialD index function point - reference index) ^ 2 ≤ _
      exact Finset.single_le_sum (fun i _ => sq_nonneg (partialD i function point - reference i)) (Finset.mem_univ index)
    exact hholder matrix component hcoercive hoperator hentries hclose hcomponentSmooth
      hcomponentEquation size (hcomponentIntegral.trans_eq hsize.symm)
  have hpointwise (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) radius) :
      gradientExcessSquare function (gradient function 0) point ≤
        3 * (holderConstant : ℝ) ^ 2 * energy * radius := by
    have hentry (index : SpatialIndex) :
        (partialD index function point - partialD index function 0) ^ 2 ≤
          (holderConstant : ℝ) ^ 2 * energy * radius := by
      have h := (hcomponent index).dist_le_of_le (closedBall_subset_ball hsmall hpoint)
        (mem_ball_self (by norm_num)) (mem_closedBall.mp hpoint)
      have habsolute : |partialD index function point - partialD index function 0| ≤
          (holderConstant : ℝ) * (size : ℝ) * Real.sqrt radius := by
        simpa only [Real.dist_eq, sub_sub_sub_cancel_right, NNReal.coe_mul,
          NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, ← Real.sqrt_eq_rpow] using h
      have hsquare := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr habsolute
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hradius, hsize] at hsquare
      exact hsquare
    rw [gradientExcessSquare_eq_sum]
    simp only [gradient_coordinate_apply, ← partialD_eq_partialDerivative]
    have hsum := Finset.sum_le_sum fun index (_ : index ∈ (Finset.univ : Finset SpatialIndex)) => hentry index
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, mul_assoc] using hsum
  have hsmoothInner : ∀ point ∈ closedBall (0 : SpatialPoint) radius,
      ContDiffAt ℝ (⊤ : ℕ∞) function point :=
    fun point hpoint => hsmooth point (closedBall_subset_closedBall (by linarith) hpoint)
  have hintegral := setIntegral_mono_on (μ := (volume : Measure SpatialPoint))
    ((gradientExcessSquare_continuousOn function (gradient function 0) _ hsmoothInner).integrableOn_compact
      (isCompact_closedBall _ _))
    ((continuousOn_const : ContinuousOn
      (fun _ : SpatialPoint => 3 * (holderConstant : ℝ) ^ 2 * energy * radius)
      (closedBall (0 : SpatialPoint) radius)).integrableOn_compact (isCompact_closedBall _ _))
    isClosed_closedBall.measurableSet hpointwise
  simp only [setIntegral_const, smul_eq_mul] at hintegral
  dsimp only [energy, outer] at hintegral
  exact hintegral.trans_eq (by ring)

end

end JSPPenrose.CompactFlatHessian
