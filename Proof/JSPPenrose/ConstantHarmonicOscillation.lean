module

public import JSPPenrose.ConstantHarmonicHessianHolder

/-!
The constant-coefficient comparison with constant source has a quantitative Hessian
oscillation bound on smaller balls. It is stated with an arbitrary
reference matrix on the outer ball and the center Hessian on the inner
ball, so it can be inserted into an excess iteration.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem hessianExcessSquare_continuousOn
    (function : SpatialPoint → ℝ) (reference : CovariantTensor) (region : Set SpatialPoint)
    (hsmooth : ∀ point ∈ region, ContDiffAt ℝ (⊤ : ℕ∞) function point) :
    ContinuousOn (hessianExcessSquare function reference) region := by
  apply continuousOn_finsetSum
  intro row _
  apply continuousOn_finsetSum
  intro column _
  have hsecond : ContinuousOn (partialD row (partialD column function)) region := by
    intro point hpoint
    have hfirst : ContDiffAt ℝ (⊤ : ℕ∞) (partialD column function) point :=
      ((hsmooth point hpoint).fderiv_right
        (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
    exact (((hfirst.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiffAt_const).continuousAt).continuousWithinAt
  exact (hsecond.sub continuousOn_const).pow 2

theorem exists_uniform_constant_harmonic_hessian_oscillation
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ constant ≥ (0 : ℝ), ∀ (matrix : CovariantTensor) (function : SpatialPoint → ℝ) (constantSource : ℝ),
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        ⟪Elliptic.matrixCLM matrix vector, vector⟫) →
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      (∀ row column, |matrix row column| ≤ matrixBound) →
      (∀ row column, |matrix row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        principalValue (fun _ => matrix) function point = constantSource) →
      ∀ (reference : CovariantTensor) {radius : ℝ}, 0 ≤ radius → radius < 1 / 2 →
      (∫ point in closedBall (0 : SpatialPoint) radius,
        hessianExcessSquare function
          (fun row column => partialD row (partialD column function) 0) point) ≤
      constant * radius * volume.real (closedBall (0 : SpatialPoint) radius) *
        (∫ point in closedBall (0 : SpatialPoint) 2, hessianExcessSquare function reference point) := by
  obtain ⟨holderConstant, hholder⟩ :=
    exists_uniform_constant_harmonic_hessian_holder ellipticity matrixBound hellipticity hmatrixBound
  refine ⟨9 * (holderConstant : ℝ) ^ 2, by positivity, ?_⟩
  intro matrix function constantSource hcoercive hoperator hentries hclose hsmooth hequation reference radius hradius hradiusSmall
  let energy : ℝ := ∫ point in closedBall (0 : SpatialPoint) 2,
    hessianExcessSquare function reference point
  have henergy : 0 ≤ energy := integral_nonneg fun point =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let size : ℝ≥0 := ⟨Real.sqrt energy, Real.sqrt_nonneg _⟩
  have hsize : energy = (size : ℝ) ^ 2 := (Real.sq_sqrt henergy).symm
  have hcomponent := hholder matrix function constantSource hcoercive hoperator hentries hclose hsmooth hequation
    reference size hsize.le
  let centerHessian : CovariantTensor := fun row column =>
    partialD row (partialD column function) 0
  have hpointwise (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) radius) :
      hessianExcessSquare function centerHessian point ≤
        9 * (holderConstant : ℝ) ^ 2 * energy * radius := by
    have hpointSmall : point ∈ ball (0 : SpatialPoint) (1 / 2) :=
      closedBall_subset_ball hradiusSmall hpoint
    have hzeroSmall : (0 : SpatialPoint) ∈ ball (0 : SpatialPoint) (1 / 2) :=
      mem_ball_self (by norm_num)
    have hentryBound (row column : SpatialIndex) :
        (partialD row (partialD column function) point - centerHessian row column) ^ 2 ≤
          (holderConstant : ℝ) ^ 2 * energy * radius := by
      have hdistance : dist point (0 : SpatialPoint) ≤ radius := mem_closedBall.mp hpoint
      have hdist := (hcomponent row column).dist_le_of_le hpointSmall hzeroSmall hdistance
      have habsolute : |partialD row (partialD column function) point - centerHessian row column| ≤
          (holderConstant : ℝ) * (size : ℝ) * Real.sqrt radius := by
        simpa only [Real.dist_eq, sub_sub_sub_cancel_right, NNReal.coe_mul, NNReal.coe_div,
          NNReal.coe_one, NNReal.coe_ofNat, ← Real.sqrt_eq_rpow, centerHessian] using hdist
      have hsquare := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr habsolute
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hradius, ← hsize] at hsquare
      exact hsquare
    have hsum := Finset.sum_le_sum fun row (_ : row ∈ (Finset.univ : Finset SpatialIndex)) =>
      Finset.sum_le_sum fun column (_ : column ∈ (Finset.univ : Finset SpatialIndex)) =>
        hentryBound row column
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hsum
    change (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (partialD row (partialD column function) point - centerHessian row column) ^ 2) ≤ _
    nlinarith only [hsum]
  have hsmoothInner : ∀ point ∈ closedBall (0 : SpatialPoint) radius,
      ContDiffAt ℝ (⊤ : ℕ∞) function point :=
    fun point hpoint => hsmooth point
      (closedBall_subset_closedBall (by linarith) hpoint)
  have hcontinuous := hessianExcessSquare_continuousOn function centerHessian
    (closedBall (0 : SpatialPoint) radius) hsmoothInner
  have hintegral := setIntegral_mono_on
    (hcontinuous.integrableOn_compact (μ := volume) (isCompact_closedBall _ _))
    ((continuousOn_const : ContinuousOn
      (fun _ : SpatialPoint => 9 * (holderConstant : ℝ) ^ 2 * energy * radius)
      (closedBall (0 : SpatialPoint) radius)).integrableOn_compact
        (μ := volume) (isCompact_closedBall _ _))
    isClosed_closedBall.measurableSet hpointwise
  simp only [setIntegral_const, smul_eq_mul] at hintegral
  change (∫ point in closedBall (0 : SpatialPoint) radius,
    hessianExcessSquare function centerHessian point) ≤ _
  change (∫ point in closedBall (0 : SpatialPoint) radius,
    hessianExcessSquare function centerHessian point) ≤
    9 * (holderConstant : ℝ) ^ 2 * radius * volume.real (closedBall (0 : SpatialPoint) radius) * energy
  nlinarith only [hintegral]

end

end JSPPenrose.CompactFlatHessian
