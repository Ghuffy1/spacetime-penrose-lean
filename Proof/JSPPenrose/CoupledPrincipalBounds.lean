module

public import JSPPenrose.CoupledScalarFlux
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Abel

/-!
Pointwise positivity and global Lipschitz bounds for the actual coupled
scalar flux at a fixed prescribed value.
-/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Set
open scoped ContDiff RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem coupledPrincipal_correction_norm (lapse : ℝ → ℝ)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ) (slope : V) :
    ((logarithmicSlope lapse height + 4) / heightResponse lapse height slope) *
      ‖normalizedSlope lapse height slope‖ ^ 2 =
        1 - axialCoefficient lapse height slope := by
  rw [normalizedSlope, norm_smul, Real.norm_eq_abs,
    abs_of_pos (fluxWeight_pos lapse hpositive height slope), mul_pow, fluxWeight_sq]
  let d := heightDenominator lapse height slope
  let r := heightResponse lapse height slope
  let k := logarithmicSlope lapse height
  have hd : 0<d := heightDenominator_pos lapse height slope
  have hr : 0<r := heightResponse_pos lapse hpositive hmonotone height slope
  have rr : r = 4+k*(1-d⁻¹) := rfl
  have relation : r*d=4*d+k*(d-1) := by rw [rr]; field_simp [hd.ne']
  change (k+4)/r*((lapse height^2/d)*‖slope‖^2)=1-4/(d*r)
  field_simp [hd.ne',hr.ne']
  dsimp only [d,heightDenominator] at relation ⊢
  nlinarith only [relation]

theorem coupledPrincipal_quadratic_bounds (lapse : ℝ → ℝ)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ) (slope direction : V) :
    axialCoefficient lapse height slope * ‖direction‖ ^ 2 ≤
      inner ℝ direction (coupledPrincipal lapse height slope direction) ∧
    inner ℝ direction (coupledPrincipal lapse height slope direction) ≤ ‖direction‖ ^ 2 := by
  let correction := (logarithmicSlope lapse height + 4) / heightResponse lapse height slope
  let vector := normalizedSlope lapse height slope
  have hcorrection : 0 ≤ correction := by
    exact div_nonneg (by linarith [logarithmicSlope_nonneg lapse hpositive hmonotone height])
      (heightResponse_pos lapse hpositive hmonotone height slope).le
  have hnorm : correction * ‖vector‖ ^ 2 = 1 - axialCoefficient lapse height slope :=
    coupledPrincipal_correction_norm lapse hpositive hmonotone height slope
  have hcauchy : inner ℝ vector direction ^ 2 ≤ ‖vector‖ ^ 2 * ‖direction‖ ^ 2 := by
    simpa only [pow_two, real_inner_self_eq_norm_sq] using
      real_inner_mul_inner_self_le vector direction
  have hweighted := mul_le_mul_of_nonneg_left hcauchy hcorrection
  have hformula : inner ℝ direction (coupledPrincipal lapse height slope direction) =
      ‖direction‖ ^ 2 - correction * inner ℝ vector direction ^ 2 := by
    simp only [coupledPrincipal, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply,
      _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm direction vector]
    ring
  rw [hformula]
  constructor
  · nlinarith [hweighted, congrArg (fun value : ℝ => value * ‖direction‖ ^ 2) hnorm]
  · exact sub_le_self _ (mul_nonneg hcorrection (sq_nonneg _))

theorem coupledPrincipal_norm_le_one (lapse : ℝ → ℝ)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ) (slope : V) : ‖coupledPrincipal lapse height slope‖ ≤ 1 := by
  let correction := (logarithmicSlope lapse height + 4) / heightResponse lapse height slope
  let vector := normalizedSlope lapse height slope
  have hcorrection : 0 ≤ correction := by
    exact div_nonneg (by linarith [logarithmicSlope_nonneg lapse hpositive hmonotone height])
      (heightResponse_pos lapse hpositive hmonotone height slope).le
  have hnorm : correction * ‖vector‖ ^ 2 ≤ 1 := by
    have hidentity := coupledPrincipal_correction_norm lapse hpositive hmonotone height slope
    have haxial := axialCoefficient_pos lapse hpositive hmonotone height slope
    dsimp only [correction, vector]
    linarith
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro direction
  rw [one_mul]
  have hweighted := mul_le_mul_of_nonneg_left hnorm
    (mul_nonneg hcorrection (sq_nonneg (inner ℝ vector direction)))
  have hformula : ‖coupledPrincipal lapse height slope direction‖ ^ 2 =
      ‖direction‖ ^ 2 - 2 * correction * inner ℝ vector direction ^ 2 +
        correction ^ 2 * inner ℝ vector direction ^ 2 * ‖vector‖ ^ 2 := by
    change ‖direction - correction • (inner ℝ vector direction • vector)‖ ^ 2 = _
    rw [smul_smul, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_comm direction vector]
    ring
  have hsquare : ‖coupledPrincipal lapse height slope direction‖ ^ 2 ≤ ‖direction‖ ^ 2 := by
    rw [hformula]
    nlinarith only [hweighted, mul_nonneg hcorrection (sq_nonneg (inner ℝ vector direction))]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsquare

theorem scalarFlux_slope_monotone (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ × V → ℝ)
    (hequation : ∀ point, heightResidual lapse (‖point.2‖ ^ 2) (height point) = point.1)
    (value : ℝ) (first second : V) :
    0 ≤ inner ℝ (scalarFlux lapse height (value, first) -
      scalarFlux lapse height (value, second)) (first - second) := by
  let direction := first - second
  let path : ℝ → V := fun time => second + time • direction
  have hpath (time : ℝ) : HasDerivAt path direction time := by
    simpa only [path, id_eq, one_smul] using!
      ((hasDerivAt_id time).smul_const direction).const_add second
  have hflux (time : ℝ) :
      HasDerivAt (fun time => scalarFlux lapse height (value, path time))
        ((fluxWeight lapse (height (value, path time)) (path time)) •
          coupledPrincipal lapse (height (value, path time)) (path time) direction) time :=
    (hasFDerivAt_scalarFlux_slope lapse hlapse hpositive hmonotone height hequation value
      (path time)).comp_hasDerivAt time (hpath time)
  have hscalar (time : ℝ) :
      HasDerivAt (fun time => inner ℝ (scalarFlux lapse height (value, path time)) direction)
        (fluxWeight lapse (height (value, path time)) (path time) *
          inner ℝ (coupledPrincipal lapse (height (value, path time)) (path time) direction)
            direction) time := by
    simpa only [inner_zero_right, zero_add, real_inner_smul_left] using
      (hflux time).inner ℝ (hasDerivAt_const time direction)
  have hnonnegative (time : ℝ) :
      0 ≤ fluxWeight lapse (height (value, path time)) (path time) *
        inner ℝ (coupledPrincipal lapse (height (value, path time)) (path time) direction)
          direction := by
    have hbound := (coupledPrincipal_quadratic_bounds lapse hpositive hmonotone
      (height (value, path time)) (path time) direction).1
    have haxial := axialCoefficient_pos lapse hpositive hmonotone
      (height (value, path time)) (path time)
    rw [real_inner_comm]
    exact mul_nonneg (fluxWeight_pos lapse hpositive _ _).le
      ((mul_nonneg haxial.le (sq_nonneg _)).trans hbound)
  have hmono := monotone_of_hasDerivAt_nonneg hscalar hnonnegative
  have hcomparison := hmono (show (0 : ℝ) ≤ 1 by norm_num)
  have hzero : path 0 = second := by simp only [path, zero_smul, add_zero]
  have hone : path 1 = first := by simp only [path, direction, one_smul]; abel
  change inner ℝ (scalarFlux lapse height (value, path 0)) direction ≤
    inner ℝ (scalarFlux lapse height (value, path 1)) direction at hcomparison
  rw [hzero, hone] at hcomparison
  simpa only [inner_sub_left] using sub_nonneg.mpr hcomparison

theorem fluxWeight_le_lapse (lapse : ℝ → ℝ) (hpositive : ∀ height, 0 < lapse height)
    (height : ℝ) (slope : V) : fluxWeight lapse height slope ≤ lapse height := by
  have hroot : 1 ≤ Real.sqrt (heightDenominator lapse height slope) :=
    Real.one_le_sqrt.mpr (one_le_heightDenominator lapse height slope)
  unfold fluxWeight
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (heightDenominator_pos lapse height slope))).mpr
  exact le_mul_of_one_le_right (hpositive height).le hroot

theorem scalarFlux_slope_lipschitz (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ × V → ℝ)
    (hequation : ∀ point, heightResidual lapse (‖point.2‖ ^ 2) (height point) = point.1)
    (bound : ℝ) (hbound : 0 ≤ bound) (hupper : ∀ height, lapse height ≤ bound)
    (value : ℝ) :
    LipschitzWith ⟨bound, hbound⟩ (fun slope => scalarFlux lapse height (value, slope)) := by
  let flux := fun p : V => scalarFlux lapse height (value,p)
  have derivative (p : V) := hasFDerivAt_scalarFlux_slope lapse hlapse hpositive hmonotone height hequation value p
  apply lipschitzWith_of_nnNorm_fderiv_le (𝕜:=ℝ) (f:=flux) (fun p => (derivative p).differentiableAt)
  intro slope
  change ‖fderiv ℝ (fun p : V => scalarFlux lapse height (value,p)) slope‖₊≤_
  rw [(derivative slope).fderiv]
  have hweight := fluxWeight_pos lapse hpositive (height (value, slope)) slope
  have hnorm : ‖fluxWeight lapse (height (value, slope)) slope •
      coupledPrincipal lapse (height (value, slope)) slope‖ ≤ bound := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hweight]
    calc
      _ ≤ fluxWeight lapse (height (value, slope)) slope :=
        mul_le_of_le_one_right hweight.le
          (coupledPrincipal_norm_le_one lapse hpositive hmonotone _ _)
      _ ≤ lapse (height (value, slope)) := fluxWeight_le_lapse lapse hpositive _ _
      _ ≤ bound := hupper _
  exact_mod_cast hnorm

end

end JSPPenrose.CoupledWarp
