module

public import JSPPenrose.CoupledHeightDerivative
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Module

/-!
The frozen-value scalar flux has the coupled principal coefficient.
Adding nonnegative viscosity increases its normalized axial coefficient.
-/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]

def fluxWeight (lapse : ℝ → ℝ) (height : ℝ) (slope : V) : ℝ :=
  lapse height / Real.sqrt (heightDenominator lapse height slope)

def axialCoefficient (lapse : ℝ → ℝ) (height : ℝ) (slope : V) : ℝ :=
  4 / (heightDenominator lapse height slope * heightResponse lapse height slope)

def normalizedSlope (lapse : ℝ → ℝ) (height : ℝ) (slope : V) : V :=
  fluxWeight lapse height slope • slope

def coupledPrincipal (lapse : ℝ → ℝ) (height : ℝ) (slope : V) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V -
    ((logarithmicSlope lapse height + 4) / heightResponse lapse height slope) •
      (innerSL ℝ (normalizedSlope lapse height slope)).smulRight
        (normalizedSlope lapse height slope)

def scalarFlux (lapse : ℝ → ℝ) (height : ℝ × V → ℝ) (point : ℝ × V) : V :=
  normalizedSlope lapse (height point) point.2

def fluxWeightDerivative (lapse : ℝ → ℝ) (height : ℝ) (slope : V) :
    (ℝ × V) →L[ℝ] ℝ :=
  (logarithmicSlope lapse height * axialCoefficient lapse height slope *
      fluxWeight lapse height slope) • ContinuousLinearMap.fst ℝ ℝ V -
    (((logarithmicSlope lapse height + 4) / heightResponse lapse height slope) *
      fluxWeight lapse height slope ^ 3) •
        (innerSL ℝ slope).comp (ContinuousLinearMap.snd ℝ ℝ V)

theorem fluxWeight_pos (lapse : ℝ → ℝ) (hpositive : ∀ height, 0 < lapse height)
    (height : ℝ) (slope : V) : 0 < fluxWeight lapse height slope :=
  div_pos (hpositive height) (Real.sqrt_pos.mpr (heightDenominator_pos lapse height slope))

theorem fluxWeight_sq (lapse : ℝ → ℝ) (height : ℝ) (slope : V) :
    fluxWeight lapse height slope ^ 2 =
      lapse height ^ 2 / heightDenominator lapse height slope := by
  rw [fluxWeight, div_pow, Real.sq_sqrt (heightDenominator_pos lapse height slope).le]

theorem axialCoefficient_pos (lapse : ℝ → ℝ) (hpositive : ∀ height, 0 < lapse height)
    (hmonotone : Monotone lapse) (height : ℝ) (slope : V) :
    0 < axialCoefficient lapse height slope :=
  div_pos (by norm_num) (mul_pos (heightDenominator_pos lapse height slope)
    (heightResponse_pos lapse hpositive hmonotone height slope))

theorem axialCoefficient_le_one (lapse : ℝ → ℝ)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ) (slope : V) : axialCoefficient lapse height slope ≤ 1 := by
  have hresponse : 4 ≤ heightResponse lapse height slope := by
    unfold heightResponse
    exact le_add_of_nonneg_right (mul_nonneg
      (logarithmicSlope_nonneg lapse hpositive hmonotone height)
      (heightFraction_nonneg lapse height slope))
  have hdenominator := one_le_heightDenominator lapse height slope
  unfold axialCoefficient
  apply (div_le_one (mul_pos (heightDenominator_pos lapse height slope)
    (heightResponse_pos lapse hpositive hmonotone height slope))).mpr
  nlinarith

theorem hasFDerivAt_fluxWeight (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ × V → ℝ)
    (hequation : ∀ point, heightResidual lapse (‖point.2‖ ^ 2) (height point) = point.1)
    (point : ℝ × V) :
    HasFDerivAt (fun other => fluxWeight lapse (height other) other.2)
      (fluxWeightDerivative lapse (height point) point.2) point := by
  have hheight := (implicitHeight_regular lapse hlapse hpositive hmonotone height hequation).2 point
  have hlapseDerivative :=
    ((hlapse.differentiable (by simp) (height point)).hasDerivAt).comp_hasFDerivAt point hheight
  have hnorm := (hasStrictFDerivAt_norm_sq point.2).hasFDerivAt.comp point
    (hasFDerivAt_snd (𝕜 := ℝ) (p := point))
  have hdenominator := ((hlapseDerivative.pow 2).mul hnorm).const_add 1
  have hweight := hdenominator.sqrt (heightDenominator_pos lapse (height point) point.2).ne'
  have hinverse := (hasDerivAt_inv
    (Real.sqrt_pos.mpr (heightDenominator_pos lapse (height point) point.2)).ne').comp_hasFDerivAt
      point hweight
  have hproduct := hlapseDerivative.mul hinverse
  have hfunction : (fun other => lapse (height other) *
      (Real.sqrt (1 + lapse (height other) ^ 2 * ‖other.2‖ ^ 2))⁻¹) =
      fun other => fluxWeight lapse (height other) other.2 := by
    funext other
    simp only [fluxWeight, heightDenominator, div_eq_mul_inv]
  change HasFDerivAt (fun other => lapse (height other) *
    (Real.sqrt (1 + lapse (height other) ^ 2 * ‖other.2‖ ^ 2))⁻¹) _ point at hproduct
  rw [hfunction] at hproduct
  apply hproduct.congr_fderiv
  apply ContinuousLinearMap.ext
  intro direction
  have hsquare := Real.sq_sqrt (heightDenominator_pos lapse (height point) point.2).le
  have hcube : fluxWeight lapse (height point) point.2 ^ 3 =
      lapse (height point) ^ 3 /
        (heightDenominator lapse (height point) point.2 *
          Real.sqrt (heightDenominator lapse (height point) point.2)) := by
    rw [fluxWeight, div_pow,
      pow_succ (Real.sqrt (heightDenominator lapse (height point) point.2)) 2, hsquare]
  dsimp only [implicitHeightDerivative, fluxWeightDerivative]
  rw [hcube]
  simp only [add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Function.comp_apply, Pi.mul_apply]
  rw [hsquare]
  have hdenominatorNonzero := (heightDenominator_pos lapse (height point) point.2).ne'
  have hresponseNonzero := (heightResponse_pos lapse hpositive hmonotone (height point) point.2).ne'
  have hlapseNonzero := (hpositive (height point)).ne'
  have hweightNonzero :=
    (Real.sqrt_pos.mpr (heightDenominator_pos lapse (height point) point.2)).ne'
  dsimp only [fluxWeight, axialCoefficient, heightResponse, heightFraction,
    logarithmicSlope, heightDenominator]
  dsimp only [heightResponse, heightFraction, logarithmicSlope, heightDenominator]
    at hdenominatorNonzero hresponseNonzero hweightNonzero
  have hd : 0 ≤ deriv lapse (height point) := hmonotone.deriv_nonneg
  have hl : 0 < lapse (height point) := hpositive _
  have hnum : lapse (height point) * 4 + lapse (height point) ^ 2 * ‖point.2‖ ^ 2 *
      deriv lapse (height point) + lapse (height point) ^ 3 * ‖point.2‖ ^ 2 * 4 ≠ 0 := by positivity
  field_simp [hdenominatorNonzero, hresponseNonzero, hlapseNonzero, hweightNonzero]
  ring_nf
  field_simp [hnum]
  ring

theorem hasFDerivAt_scalarFlux (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ × V → ℝ)
    (hequation : ∀ point, heightResidual lapse (‖point.2‖ ^ 2) (height point) = point.1)
    (point : ℝ × V) :
    HasFDerivAt (scalarFlux lapse height)
      (((logarithmicSlope lapse (height point) * axialCoefficient lapse (height point) point.2) •
          (ContinuousLinearMap.fst ℝ ℝ V).smulRight
            (normalizedSlope lapse (height point) point.2)) +
        (fluxWeight lapse (height point) point.2 • coupledPrincipal lapse (height point) point.2).comp
          (ContinuousLinearMap.snd ℝ ℝ V)) point := by
  have h := (hasFDerivAt_fluxWeight lapse hlapse hpositive hmonotone height hequation point).smul
    (hasFDerivAt_snd (𝕜 := ℝ) (p := point))
  change HasFDerivAt (scalarFlux lapse height) _ point at h
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro direction
  simp only [coupledPrincipal, normalizedSlope, fluxWeightDerivative,
    add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, real_inner_smul_left, smul_sub,
    sub_smul, smul_smul]
  module

theorem hasFDerivAt_scalarFlux_slope (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ × V → ℝ)
    (hequation : ∀ point, heightResidual lapse (‖point.2‖ ^ 2) (height point) = point.1)
    (value : ℝ) (slope : V) :
    HasFDerivAt (fun other => scalarFlux lapse height (value, other))
      (fluxWeight lapse (height (value, slope)) slope •
        coupledPrincipal lapse (height (value, slope)) slope) slope := by
  have h := (hasFDerivAt_scalarFlux lapse hlapse hpositive hmonotone height hequation
    (value, slope)).comp slope (hasFDerivAt_prodMk_right value slope)
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro direction
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', zero_smul, smul_zero, zero_add]

theorem hasDerivAt_fluxWeight_value (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ × V → ℝ)
    (hequation : ∀ point, heightResidual lapse (‖point.2‖ ^ 2) (height point) = point.1)
    (value : ℝ) (slope : V) :
    HasDerivAt (fun other => fluxWeight lapse (height (other, slope)) slope)
      (logarithmicSlope lapse (height (value, slope)) *
        axialCoefficient lapse (height (value, slope)) slope *
          fluxWeight lapse (height (value, slope)) slope) value := by
  have h := (hasFDerivAt_fluxWeight lapse hlapse hpositive hmonotone height hequation
    (value, slope)).comp_hasDerivAt value ((hasDerivAt_id value).prodMk (hasDerivAt_const value slope))
  simpa only [fluxWeightDerivative, sub_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, inner_zero_right, mul_zero, sub_zero, mul_one, smul_eq_mul, Function.comp_def, id_eq] using h

theorem hasDerivAt_scalarFlux_value (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ × V → ℝ)
    (hequation : ∀ point, heightResidual lapse (‖point.2‖ ^ 2) (height point) = point.1)
    (value : ℝ) (slope : V) :
    HasDerivAt (fun other => scalarFlux lapse height (other, slope))
      ((logarithmicSlope lapse (height (value, slope)) *
        axialCoefficient lapse (height (value, slope)) slope) •
          normalizedSlope lapse (height (value, slope)) slope) value := by
  have h := (hasFDerivAt_scalarFlux lapse hlapse hpositive hmonotone height hequation
    (value, slope)).comp_hasDerivAt value ((hasDerivAt_id value).prodMk (hasDerivAt_const value slope))
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    one_smul, map_zero, smul_zero, add_zero, Function.comp_def, id_eq] using h

theorem coupledPrincipal_slope (lapse : ℝ → ℝ) (hpositive : ∀ height, 0 < lapse height)
    (hmonotone : Monotone lapse) (height : ℝ) (slope : V) :
    coupledPrincipal lapse height slope slope = axialCoefficient lapse height slope • slope := by
  have hcoefficient : 1 - ((logarithmicSlope lapse height + 4) /
      heightResponse lapse height slope) * (fluxWeight lapse height slope ^ 2 * ‖slope‖ ^ 2) =
      axialCoefficient lapse height slope := by
    rw [fluxWeight_sq]
    have hdenominator := (heightDenominator_pos lapse height slope).ne'
    have hresponse := (heightResponse_pos lapse hpositive hmonotone height slope).ne'
    have hlapse := (hpositive height).ne'
    dsimp only [heightResponse, logarithmicSlope, heightFraction,
      heightDenominator, axialCoefficient]
    dsimp only [heightDenominator, heightResponse, heightFraction, logarithmicSlope]
      at hdenominator hresponse
    have hd : 0 ≤ deriv lapse height := hmonotone.deriv_nonneg
    have hl : 0 < lapse height := hpositive height
    have hnum : lapse height * 4 + lapse height ^ 2 * deriv lapse height * ‖slope‖ ^ 2 +
        lapse height ^ 3 * ‖slope‖ ^ 2 * 4 ≠ 0 := by positivity
    field_simp [hdenominator, hresponse, hlapse]
    ring_nf
    field_simp [hnum]
    ring
  simp only [coupledPrincipal, normalizedSlope, sub_apply,
    ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_smul_left, real_inner_self_eq_norm_sq, smul_smul]
  calc
    _ = (1 - ((logarithmicSlope lapse height + 4) / heightResponse lapse height slope) *
        (fluxWeight lapse height slope ^ 2 * ‖slope‖ ^ 2)) • slope := by module
    _ = axialCoefficient lapse height slope • slope :=
      congrArg (fun coefficient : ℝ => coefficient • slope) hcoefficient

-- Retain the published section instance for this theorem.
set_option linter.unusedSectionVars false in
theorem coupledPrincipal_transverse (lapse : ℝ → ℝ) (height : ℝ) (slope direction : V)
    (horthogonal : inner ℝ slope direction = 0) :
    coupledPrincipal lapse height slope direction = direction := by
  simp only [coupledPrincipal, normalizedSlope, sub_apply,
    ContinuousLinearMap.id_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    real_inner_smul_left, horthogonal, mul_zero, zero_smul, smul_zero, sub_zero]

theorem hasFDerivAt_viscousScalarFlux_slope (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ × V → ℝ)
    (hequation : ∀ point, heightResidual lapse (‖point.2‖ ^ 2) (height point) = point.1)
    (value : ℝ) (slope : V) (viscosity : ℝ) :
    HasFDerivAt (fun other => scalarFlux lapse height (value, other) + viscosity • other)
      (fluxWeight lapse (height (value, slope)) slope •
        coupledPrincipal lapse (height (value, slope)) slope +
          viscosity • ContinuousLinearMap.id ℝ V) slope :=
  (hasFDerivAt_scalarFlux_slope lapse hlapse hpositive hmonotone height hequation value slope).add
    ((hasFDerivAt_id slope).const_smul viscosity)

def viscousAxialCoefficient (lapse : ℝ → ℝ) (height : ℝ) (slope : V) (viscosity : ℝ) : ℝ :=
  (fluxWeight lapse height slope * axialCoefficient lapse height slope + viscosity) /
    (fluxWeight lapse height slope + viscosity)

theorem axialCoefficient_le_viscous (lapse : ℝ → ℝ)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ) (slope : V) {viscosity : ℝ} (hviscosity : 0 ≤ viscosity) :
    axialCoefficient lapse height slope ≤ viscousAxialCoefficient lapse height slope viscosity := by
  have hdenominator : 0 < fluxWeight lapse height slope + viscosity :=
    add_pos_of_pos_of_nonneg (fluxWeight_pos lapse hpositive height slope) hviscosity
  unfold viscousAxialCoefficient
  apply (le_div_iff₀ hdenominator).mpr
  have hproduct := mul_nonneg hviscosity (sub_nonneg.mpr
    (axialCoefficient_le_one lapse hpositive hmonotone height slope))
  nlinarith

-- The identity also holds without the sign condition. Retain the original named argument.
set_option linter.unusedVariables false in
theorem normalizedViscousPrincipal_slope (lapse : ℝ → ℝ)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ) (slope : V)
    {viscosity : ℝ} (hviscosity : 0 ≤ viscosity) :
    ((fluxWeight lapse height slope + viscosity)⁻¹ •
      (fluxWeight lapse height slope • coupledPrincipal lapse height slope +
        viscosity • ContinuousLinearMap.id ℝ V)) slope =
      viscousAxialCoefficient lapse height slope viscosity • slope := by
  simp only [smul_apply, add_apply,
    coupledPrincipal_slope lapse hpositive hmonotone, ContinuousLinearMap.id_apply, smul_smul,
    ← add_smul, viscousAxialCoefficient, div_eq_mul_inv]
  congr 1
  ring

theorem normalizedViscousPrincipal_transverse (lapse : ℝ → ℝ)
    (hpositive : ∀ height, 0 < lapse height) (height : ℝ) (slope direction : V)
    {viscosity : ℝ} (hviscosity : 0 ≤ viscosity)
    (horthogonal : inner ℝ slope direction = 0) :
    ((fluxWeight lapse height slope + viscosity)⁻¹ •
      (fluxWeight lapse height slope • coupledPrincipal lapse height slope +
        viscosity • ContinuousLinearMap.id ℝ V)) direction = direction := by
  have hnonzero : fluxWeight lapse height slope + viscosity ≠ 0 :=
    (add_pos_of_pos_of_nonneg (fluxWeight_pos lapse hpositive height slope) hviscosity).ne'
  simp only [smul_apply, add_apply,
    coupledPrincipal_transverse lapse height slope direction horthogonal,
    ContinuousLinearMap.id_apply, ← add_smul, smul_smul, inv_mul_cancel₀ hnonzero, one_smul]

end

end JSPPenrose.CoupledWarp
