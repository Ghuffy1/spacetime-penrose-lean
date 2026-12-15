module

public import JSPPenrose.CoupledImplicitHeight
public import JSPPenrose.SmoothImplicitHeight
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
The actual implicit height is smooth in the prescribed value and gradient.
Its first derivative follows from the residual equation and local uniqueness.
-/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]

def heightDenominator (lapse : ℝ → ℝ) (height : ℝ) (slope : V) : ℝ :=
  1 + lapse height ^ 2 * ‖slope‖ ^ 2

def logarithmicSlope (lapse : ℝ → ℝ) (height : ℝ) : ℝ :=
  deriv lapse height / lapse height

def heightFraction (lapse : ℝ → ℝ) (height : ℝ) (slope : V) : ℝ :=
  1 - (heightDenominator lapse height slope)⁻¹

def heightResponse (lapse : ℝ → ℝ) (height : ℝ) (slope : V) : ℝ :=
  4 + logarithmicSlope lapse height * heightFraction lapse height slope

def implicitResidual (lapse : ℝ → ℝ) (point : (ℝ × V) × ℝ) : ℝ :=
  heightResidual lapse (‖point.1.2‖ ^ 2) point.2 - point.1.1

def implicitHeightDerivative (lapse : ℝ → ℝ) (height : ℝ) (slope : V) :
    (ℝ × V) →L[ℝ] ℝ :=
  (heightResponse lapse height slope)⁻¹ •
    (4 • ContinuousLinearMap.fst ℝ ℝ V -
      (lapse height ^ 2 / heightDenominator lapse height slope) •
        (innerSL ℝ slope).comp (ContinuousLinearMap.snd ℝ ℝ V))

-- Keep the original public instance parameters for existing callers.
set_option linter.unusedSectionVars false in
theorem one_le_heightDenominator (lapse : ℝ → ℝ) (height : ℝ) (slope : V) :
    1 ≤ heightDenominator lapse height slope := by
  unfold heightDenominator
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem heightDenominator_pos (lapse : ℝ → ℝ) (height : ℝ) (slope : V) :
    0 < heightDenominator lapse height slope :=
  lt_of_lt_of_le zero_lt_one (one_le_heightDenominator lapse height slope)

theorem heightFraction_nonneg (lapse : ℝ → ℝ) (height : ℝ) (slope : V) :
    0 ≤ heightFraction lapse height slope := by
  unfold heightFraction
  apply sub_nonneg.mpr
  exact (inv_le_one₀ (heightDenominator_pos lapse height slope)).mpr
    (one_le_heightDenominator lapse height slope)

theorem logarithmicSlope_nonneg (lapse : ℝ → ℝ) (hpositive : ∀ height, 0 < lapse height)
    (hmonotone : Monotone lapse) (height : ℝ) :
    0 ≤ logarithmicSlope lapse height :=
  div_nonneg hmonotone.deriv_nonneg (hpositive height).le

theorem logarithmicSlope_eq_deriv_log (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (height : ℝ) :
    logarithmicSlope lapse height = deriv (fun value => Real.log (lapse value)) height := by
  exact (((hlapse.differentiable (by simp) height).hasDerivAt).log
    (hpositive height).ne').deriv.symm

theorem heightResponse_pos (lapse : ℝ → ℝ) (hpositive : ∀ height, 0 < lapse height)
    (hmonotone : Monotone lapse) (height : ℝ) (slope : V) :
    0 < heightResponse lapse height slope := by
  have hproduct := mul_nonneg (logarithmicSlope_nonneg lapse hpositive hmonotone height)
    (heightFraction_nonneg lapse height slope)
  unfold heightResponse
  linarith

theorem implicitResidual_smooth (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse) :
    ContDiff ℝ ∞ (implicitResidual (V := V) lapse) := by
  have hdenominator : ContDiff ℝ ∞
      (fun point : (ℝ × V) × ℝ => heightDenominator lapse point.2 point.1.2) :=
    contDiff_const.add (((hlapse.comp contDiff_snd).pow 2).mul
      ((contDiff_norm_sq ℝ).comp contDiff_fst.snd))
  exact (contDiff_snd.add ((hdenominator.log
    (fun point => (heightDenominator_pos lapse point.2 point.1.2).ne')).div_const 8)).sub
      contDiff_fst.fst

theorem fderiv_implicitResidual_apply (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (point direction : (ℝ × V) × ℝ) :
    fderiv ℝ (implicitResidual lapse) point direction =
      (heightResponse lapse point.2 point.1.2 / 4) * direction.2 +
        lapse point.2 ^ 2 / (4 * heightDenominator lapse point.2 point.1.2) *
          inner ℝ point.1.2 direction.1.2 - direction.1.1 := by
  have hheight := hasFDerivAt_snd (𝕜 := ℝ) (p := point)
  have hinput := hasFDerivAt_fst (𝕜 := ℝ) (p := point)
  have hlapseDerivative :=
    ((hlapse.differentiable (by simp) point.2).hasDerivAt).comp_hasFDerivAt point hheight
  have hnorm := (hasStrictFDerivAt_norm_sq point.1.2).hasFDerivAt.comp point hinput.snd
  have hdenominator := ((hlapseDerivative.pow 2).mul hnorm).const_add 1
  have hlog := hdenominator.log (heightDenominator_pos lapse point.2 point.1.2).ne'
  have hresidual := (hheight.add (hlog.mul_const ((8 : ℝ)⁻¹))).sub hinput.fst
  have hfunction : (fun other : (ℝ × V) × ℝ =>
      other.2 + Real.log (1 + lapse other.2 ^ 2 * ‖other.1.2‖ ^ 2) * (8 : ℝ)⁻¹ -
        other.1.1) = implicitResidual lapse := by
    funext other
    simp only [implicitResidual, heightResidual, div_eq_mul_inv]
  change HasFDerivAt (fun other : (ℝ × V) × ℝ =>
    other.2 + Real.log (1 + lapse other.2 ^ 2 * ‖other.1.2‖ ^ 2) * (8 : ℝ)⁻¹ -
      other.1.1) _ point at hresidual
  rw [hfunction] at hresidual
  rw [hresidual.fderiv]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Pi.mul_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Function.comp_apply]
  have hlapseNonzero := (hpositive point.2).ne'
  have hdenominatorNonzero : 1 + lapse point.2 ^ 2 * ‖point.1.2‖ ^ 2 ≠ 0 :=
    (heightDenominator_pos lapse point.2 point.1.2).ne'
  dsimp only [heightResponse, logarithmicSlope, heightFraction, heightDenominator]
  field_simp [hlapseNonzero, hdenominatorNonzero]
  ring

theorem implicitHeight_regular (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ × V → ℝ)
    (hequation : ∀ point, heightResidual lapse (‖point.2‖ ^ 2) (height point) = point.1) :
    ContDiff ℝ ∞ height ∧ ∀ point,
      HasFDerivAt height (implicitHeightDerivative lapse (height point) point.2) point := by
  have hlocal (point : ℝ × V) : ContDiffAt ℝ ∞ height point ∧
      HasFDerivAt height (implicitHeightDerivative lapse (height point) point.2) point := by
    let base : (ℝ × V) × ℝ := (point, height point)
    have hzero : implicitResidual lapse base = 0 := sub_eq_zero.mpr (hequation point)
    have hvertical : fderiv ℝ (implicitResidual lapse) base (0, 1) =
        heightResponse lapse (height point) point.2 / 4 := by
      simpa only [base, Prod.fst_zero, Prod.snd_zero, inner_zero_right,
        mul_zero, sub_zero, mul_one, add_zero] using
        fderiv_implicitResidual_apply lapse hlapse hpositive base (0, 1)
    have hverticalNonzero : fderiv ℝ (implicitResidual lapse) base (0, 1) ≠ 0 := by
      rw [hvertical]
      exact div_ne_zero (heightResponse_pos lapse hpositive hmonotone _ _).ne' (by norm_num)
    obtain ⟨localHeight, neighborhood, ambientNeighborhood, hopen, hpoint, _hambientOpen,
        _hbase, _hsubset, hsmooth, _hvalue, hlocalEquation, _hunique, hderivative⟩ :=
      exists_smooth_implicit_height (implicitResidual lapse) univ isOpen_univ
        (implicitResidual_smooth lapse hlapse).contDiffOn base (mem_univ _) hverticalNonzero
    have hequal : EqOn height localHeight neighborhood := by
      intro other hother
      have hresidual := (hlocalEquation other hother).2
      rw [hzero] at hresidual
      have hlocalValue : heightResidual lapse (‖other.2‖ ^ 2) (localHeight other) = other.1 :=
        sub_eq_zero.mp hresidual
      exact (heightResidual_strictMono lapse (fun time => (hpositive time).le) hmonotone
        (sq_nonneg ‖other.2‖)).injective ((hequation other).trans hlocalValue.symm)
    have hnear : height =ᶠ[𝓝 point] localHeight := by
      filter_upwards [hopen.mem_nhds hpoint] with other hother
      exact hequal hother
    refine ⟨((hsmooth point hpoint).contDiffAt (hopen.mem_nhds hpoint)).congr_of_eventuallyEq
      hnear, ?_⟩
    apply (hderivative.congr_of_eventuallyEq hnear).congr_fderiv
    apply ContinuousLinearMap.ext
    intro direction
    simp only [implicitHeightDerivative, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    change -(fderiv ℝ (implicitResidual lapse) base (0, 1))⁻¹ *
        fderiv ℝ (implicitResidual lapse) base (direction, 0) =
      (heightResponse lapse (height point) point.2)⁻¹ *
        (4 * direction.1 - lapse (height point) ^ 2 /
          heightDenominator lapse (height point) point.2 * inner ℝ point.2 direction.2)
    rw [hvertical, fderiv_implicitResidual_apply lapse hlapse hpositive]
    simp only [base, mul_zero, zero_add]
    have hresponse := (heightResponse_pos lapse hpositive hmonotone (height point) point.2).ne'
    have hdenominator := (heightDenominator_pos lapse (height point) point.2).ne'
    field_simp [hresponse, hdenominator]
    ring
  exact ⟨contDiff_iff_contDiffAt.mpr (fun point => (hlocal point).1), fun point => (hlocal point).2⟩

theorem fderiv_implicitHeight_apply (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ × V → ℝ)
    (hequation : ∀ point, heightResidual lapse (‖point.2‖ ^ 2) (height point) = point.1)
    (point direction : ℝ × V) :
    fderiv ℝ height point direction =
      (4 * direction.1 - lapse (height point) ^ 2 /
        heightDenominator lapse (height point) point.2 * inner ℝ point.2 direction.2) /
          heightResponse lapse (height point) point.2 := by
  rw [((implicitHeight_regular lapse hlapse hpositive hmonotone height hequation).2 point).fderiv]
  simp only [implicitHeightDerivative, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, smul_eq_mul, div_eq_mul_inv]
  ring

end

end JSPPenrose.CoupledWarp

