import JSPPenrose.EndNormalFlux

/-! A smooth radial averaging weight with an explicit compactly supported primitive. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Mean
open Twist SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 105000

local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
local notation "G" => Develop.Form SpatialPoint

variable {x y z v : E} {t r : ℝ}

def phase (y : E) := 1 - ‖y‖ ^ 2
def primitive (y : E) := -expNegInvGlue (phase y)
def kernel (y : E) := 2 * ((phase y)⁻¹ ^ 2 * expNegInvGlue (phase y))

lemma phase_smooth : ContDiff ℝ ∞ phase :=
  contDiff_const.sub (contDiff_norm_sq ℝ)

lemma primitive_smooth : ContDiff ℝ ∞ primitive :=
  (expNegInvGlue.contDiff.comp phase_smooth).neg

lemma kernel_smooth : ContDiff ℝ ∞ kernel := by
  have hp : ContDiff ℝ ∞ (fun a : ℝ => a⁻¹ ^ 2 * expNegInvGlue a) := by
    convert! (expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤)
        ((Polynomial.X : Polynomial ℝ)^2)) using 1
    funext a
    rw [Polynomial.eval_pow,Polynomial.eval_X]
  exact contDiff_const.mul (hp.comp phase_smooth)

lemma primitive_zero (hy : 1 ≤ ‖y‖) : primitive y = 0 := by
  have h : phase y ≤ 0 := by unfold phase; nlinarith
  rw [primitive,expNegInvGlue.zero_of_nonpos h,neg_zero]

lemma kernel_zero (hy : 1 ≤ ‖y‖) : kernel y = 0 := by
  have h : phase y ≤ 0 := by unfold phase; nlinarith
  rw [kernel,expNegInvGlue.zero_of_nonpos h,mul_zero,mul_zero]

lemma supported {F : Type*} [Zero F] {f : E → F} (h : ∀ {x}, 1 ≤ ‖x‖ → f x = 0) :
    HasCompactSupport f := by
  apply (isCompact_closedBall (0:E) 1).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun hn => hx (h hn.le)

lemma kernel_compact : HasCompactSupport kernel := supported kernel_zero
lemma primitive_compact : HasCompactSupport primitive := supported primitive_zero

def mass := ∫ y, kernel y

lemma mass_positive : 0 < mass := by
  apply kernel_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    kernel_compact (x := 0)
  · exact fun y => mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))
  · simp [kernel,phase]

lemma glue_diff (a : ℝ) :
    HasDerivAt expNegInvGlue (a⁻¹ ^ 2 * expNegInvGlue a) a := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 a

lemma primitive_diff (y : E) : fderiv ℝ primitive y = kernel y • innerSL ℝ y := by
  have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub 1
  have ht := ((glue_diff (phase y)).comp_hasFDerivAt y h).neg
  change HasFDerivAt primitive _ y at ht
  rw [ht.fderiv]
  simp only [kernel,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_ofNat,smul_neg,neg_neg,smul_smul]
  rw [mul_comm]

end Robinson.Mean

end JSPPenrose.FixedProfileJet.ExhaustionData
