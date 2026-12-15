module

public import WeakPenrose.CoupledHeightDerivative
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
Implicit differentiation through a varying nonnegative squared norm. The
local implicit extension is smooth even when the squared norm is zero.
-/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Set
open scoped ContDiff Topology

def normSquareResidual (lapse : ℝ → ℝ) (point : (ℝ × ℝ) × ℝ) : ℝ :=
  heightResidual lapse point.1.2 point.2 - point.1.1

def normSquareDomain (lapse : ℝ → ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {point | 0 < 1 + lapse point.2 ^ 2 * point.1.2}

def normSquareResponse (lapse : ℝ → ℝ) (height normSq : ℝ) : ℝ :=
  4 + logarithmicSlope lapse height * (1 - (1 + lapse height ^ 2 * normSq)⁻¹)

def normSquareFluxWeight (lapse : ℝ → ℝ) (height normSq : ℝ) : ℝ :=
  lapse height / Real.sqrt (1 + lapse height ^ 2 * normSq)

theorem normSquareResponse_pos (lapse : ℝ → ℝ)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height normSq : ℝ) (hnormSq : 0 ≤ normSq) :
    0 < normSquareResponse lapse height normSq := by
  have hdenominator : 1 ≤ 1 + lapse height ^ 2 * normSq :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hnormSq)
  have hfraction : 0 ≤ 1 - (1 + lapse height ^ 2 * normSq)⁻¹ :=
    sub_nonneg.mpr ((inv_le_one₀ (zero_lt_one.trans_le hdenominator)).mpr hdenominator)
  have hproduct := mul_nonneg (logarithmicSlope_nonneg lapse hpositive hmonotone height) hfraction
  unfold normSquareResponse
  linarith

theorem normSquareDomain_isOpen (lapse : ℝ → ℝ) (hlapse : Continuous lapse) :
    IsOpen (normSquareDomain lapse) :=
  isOpen_lt continuous_const
    (continuous_const.add (((hlapse.comp continuous_snd).pow 2).mul continuous_fst.snd))

theorem normSquareResidual_smooth (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse) :
    ContDiffOn ℝ ∞ (normSquareResidual lapse) (normSquareDomain lapse) := by
  have hdenominator : ContDiff ℝ ∞
      (fun point : (ℝ × ℝ) × ℝ => 1 + lapse point.2 ^ 2 * point.1.2) :=
    contDiff_const.add (((hlapse.comp contDiff_snd).pow 2).mul contDiff_fst.snd)
  have hlog : ContDiffOn ℝ ∞
      (fun point : (ℝ × ℝ) × ℝ => Real.log (1 + lapse point.2 ^ 2 * point.1.2))
      (normSquareDomain lapse) :=
    hdenominator.contDiffOn.log (fun point hpoint =>
      (show 0 < 1 + lapse point.2 ^ 2 * point.1.2 from hpoint).ne')
  exact (contDiffOn_snd.add (hlog.div_const 8)).sub contDiffOn_fst.fst

theorem fderiv_normSquareResidual_apply (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (point direction : (ℝ × ℝ) × ℝ)
    (hdenominator : 0 < 1 + lapse point.2 ^ 2 * point.1.2) :
    fderiv ℝ (normSquareResidual lapse) point direction =
      (normSquareResponse lapse point.2 point.1.2 / 4) * direction.2 +
        lapse point.2 ^ 2 / (8 * (1 + lapse point.2 ^ 2 * point.1.2)) * direction.1.2 -
          direction.1.1 := by
  have hheight := hasFDerivAt_snd (𝕜 := ℝ) (p := point)
  have hinput := hasFDerivAt_fst (𝕜 := ℝ) (p := point)
  have hlapseDerivative :=
    ((hlapse.differentiable (by simp) point.2).hasDerivAt).comp_hasFDerivAt point hheight
  have hdenominatorDerivative := ((hlapseDerivative.pow 2).mul hinput.snd).const_add 1
  have hlog := hdenominatorDerivative.log hdenominator.ne'
  have hresidual := (hheight.add (hlog.mul_const ((8 : ℝ)⁻¹))).sub hinput.fst
  have hfunction : (fun other : (ℝ × ℝ) × ℝ =>
      other.2 + Real.log (1 + lapse other.2 ^ 2 * other.1.2) * (8 : ℝ)⁻¹ - other.1.1) =
      normSquareResidual lapse := by
    funext other
    simp only [normSquareResidual, heightResidual, div_eq_mul_inv]
  change HasFDerivAt (fun other : (ℝ × ℝ) × ℝ =>
    other.2 + Real.log (1 + lapse other.2 ^ 2 * other.1.2) * (8 : ℝ)⁻¹ - other.1.1) _ point at hresidual
  rw [hfunction] at hresidual
  rw [hresidual.fderiv]
  simp only [add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Function.comp_apply]
  unfold normSquareResponse logarithmicSlope
  field_simp [hdenominator.ne', (hpositive point.2).ne']
  ring

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem hasFDerivAt_height_of_normSquare_equation
    (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height value normSq : X → ℝ) {point : X}
    (hvalue : DifferentiableAt ℝ value point) (hnormSq : DifferentiableAt ℝ normSq point)
    (hnonnegative : ∀ᶠ other in 𝓝 point, 0 ≤ normSq other)
    (hequation : ∀ᶠ other in 𝓝 point,
      heightResidual lapse (normSq other) (height other) = value other) :
    HasFDerivAt height
      ((normSquareResponse lapse (height point) (normSq point))⁻¹ •
        (4 • fderiv ℝ value point -
          (lapse (height point) ^ 2 / (2 * (1 + lapse (height point) ^ 2 * normSq point))) •
            fderiv ℝ normSq point)) point := by
  let parameter : X → ℝ × ℝ := fun other => (value other, normSq other)
  let base : (ℝ × ℝ) × ℝ := (parameter point, height point)
  have hnonnegativePoint := hnonnegative.self_of_nhds
  have hbasePositive : 0 < 1 + lapse base.2 ^ 2 * base.1.2 := by
    dsimp only [base, parameter]
    positivity
  have hbaseDomain : base ∈ normSquareDomain lapse := hbasePositive
  have hzero : normSquareResidual lapse base = 0 :=
    sub_eq_zero.mpr hequation.self_of_nhds
  have hvertical : fderiv ℝ (normSquareResidual lapse) base (0, 1) =
      normSquareResponse lapse (height point) (normSq point) / 4 := by
    simpa only [base, parameter, Prod.fst_zero, Prod.snd_zero, mul_one,
      mul_zero, add_zero, sub_zero] using
      fderiv_normSquareResidual_apply lapse hlapse hpositive base (0, 1) hbasePositive
  have hresponse := normSquareResponse_pos lapse hpositive hmonotone
    (height point) (normSq point) hnonnegative.self_of_nhds
  have hverticalNonzero : fderiv ℝ (normSquareResidual lapse) base (0, 1) ≠ 0 := by
    rw [hvertical]
    exact div_ne_zero hresponse.ne' (by norm_num)
  obtain ⟨localHeight, neighborhood, ambientNeighborhood, hopen, hparameter, _hambientOpen,
      _hbase, _hsubset, hsmooth, _hcenter, hlocalEquation, _hunique, hderivative⟩ :=
    exists_smooth_implicit_height (normSquareResidual lapse) (normSquareDomain lapse)
      (normSquareDomain_isOpen lapse hlapse.continuous) (normSquareResidual_smooth lapse hlapse)
      base hbaseDomain hverticalNonzero
  have hnearParameter : ∀ᶠ other in 𝓝 point, parameter other ∈ neighborhood :=
    (hvalue.continuousAt.prodMk hnormSq.continuousAt).preimage_mem_nhds (hopen.mem_nhds hparameter)
  have hequal : height =ᶠ[𝓝 point] localHeight ∘ parameter := by
    filter_upwards [hnearParameter, hnonnegative, hequation] with other hparameterOther hnonnegativeOther hequationOther
    have hlocal := (hlocalEquation (parameter other) hparameterOther).2
    rw [hzero] at hlocal
    have hlocalValue : heightResidual lapse (normSq other) (localHeight (parameter other)) = value other :=
      sub_eq_zero.mp hlocal
    exact (heightResidual_strictMono lapse (fun time => (hpositive time).le) hmonotone
      hnonnegativeOther).injective (hequationOther.trans hlocalValue.symm)
  have hcomposition := hderivative.comp point (hvalue.hasFDerivAt.prodMk hnormSq.hasFDerivAt)
  apply (hcomposition.congr_of_eventuallyEq hequal).congr_fderiv
  apply ContinuousLinearMap.ext
  intro direction
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    sub_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.prod_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  change -(fderiv ℝ (normSquareResidual lapse) base (0, 1))⁻¹ *
      fderiv ℝ (normSquareResidual lapse) base
        ((fderiv ℝ value point direction, fderiv ℝ normSq point direction), 0) =
    (normSquareResponse lapse (height point) (normSq point))⁻¹ *
      (4 * fderiv ℝ value point direction -
        (lapse (height point) ^ 2 / (2 * (1 + lapse (height point) ^ 2 * normSq point))) *
          fderiv ℝ normSq point direction)
  rw [hvertical, fderiv_normSquareResidual_apply lapse hlapse hpositive _ _ hbasePositive]
  dsimp only [base, parameter]
  simp only [mul_zero, zero_add]
  field_simp [hresponse.ne', hbasePositive.ne']
  ring

theorem hasFDerivAt_fluxWeight_of_normSquare_equation
    (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height value normSq : X → ℝ) {point : X}
    (hvalue : DifferentiableAt ℝ value point) (hnormSq : DifferentiableAt ℝ normSq point)
    (hnonnegative : ∀ᶠ other in 𝓝 point, 0 ≤ normSq other)
    (hequation : ∀ᶠ other in 𝓝 point,
      heightResidual lapse (normSq other) (height other) = value other) :
    HasFDerivAt (fun other => normSquareFluxWeight lapse (height other) (normSq other))
      ((logarithmicSlope lapse (height point) *
          (4 / ((1 + lapse (height point) ^ 2 * normSq point) *
            normSquareResponse lapse (height point) (normSq point))) *
          normSquareFluxWeight lapse (height point) (normSq point)) • fderiv ℝ value point -
        (((logarithmicSlope lapse (height point) + 4) /
          (2 * normSquareResponse lapse (height point) (normSq point))) *
            normSquareFluxWeight lapse (height point) (normSq point) ^ 3) •
              fderiv ℝ normSq point) point := by
  have hheight := hasFDerivAt_height_of_normSquare_equation lapse hlapse hpositive hmonotone
    height value normSq hvalue hnormSq hnonnegative hequation
  have hlapseDerivative :=
    ((hlapse.differentiable (by simp) (height point)).hasDerivAt).comp_hasFDerivAt point hheight
  have hdenominator := ((hlapseDerivative.pow 2).mul hnormSq.hasFDerivAt).const_add 1
  have hpositiveDenominator : 0 < 1 + lapse (height point) ^ 2 * normSq point := by
    have hnonnegativePoint := hnonnegative.self_of_nhds
    positivity
  have hweight := hdenominator.sqrt hpositiveDenominator.ne'
  have hinverse := (hasDerivAt_inv (Real.sqrt_pos.mpr hpositiveDenominator).ne').comp_hasFDerivAt
    point hweight
  have hproduct := hlapseDerivative.mul hinverse
  have hfunction : (fun other => lapse (height other) *
      (Real.sqrt (1 + lapse (height other) ^ 2 * normSq other))⁻¹) =
      fun other => normSquareFluxWeight lapse (height other) (normSq other) := by
    funext other
    simp only [normSquareFluxWeight, div_eq_mul_inv]
  change HasFDerivAt (fun other => lapse (height other) *
    (Real.sqrt (1 + lapse (height other) ^ 2 * normSq other))⁻¹) _ point at hproduct
  rw [hfunction] at hproduct
  apply hproduct.congr_fderiv
  apply ContinuousLinearMap.ext
  intro direction
  have hsquare := Real.sq_sqrt hpositiveDenominator.le
  have hcube : normSquareFluxWeight lapse (height point) (normSq point) ^ 3 =
      lapse (height point) ^ 3 / ((1 + lapse (height point) ^ 2 * normSq point) *
        Real.sqrt (1 + lapse (height point) ^ 2 * normSq point)) := by
    rw [normSquareFluxWeight, div_pow,
      pow_succ (Real.sqrt (1 + lapse (height point) ^ 2 * normSq point)) 2, hsquare]
  rw [hcube]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Pi.mul_apply, Function.comp_apply]
  rw [hsquare]
  have hresponse := (normSquareResponse_pos lapse hpositive hmonotone
    (height point) (normSq point) hnonnegative.self_of_nhds).ne'
  have hlapseNonzero := (hpositive (height point)).ne'
  have hweightNonzero := (Real.sqrt_pos.mpr hpositiveDenominator).ne'
  have hnormNonneg := hnonnegative.self_of_nhds
  have hlapsePos := hpositive (height point)
  have hderivNonneg : 0 ≤ deriv lapse (height point) := hmonotone.deriv_nonneg
  have hresponseNumerator : lapse (height point) * 4 +
      lapse (height point) ^ 2 * normSq point * deriv lapse (height point) +
      lapse (height point) ^ 3 * normSq point * 4 ≠ 0 := ne_of_gt (by positivity)
  dsimp only [normSquareFluxWeight, normSquareResponse, logarithmicSlope]
  dsimp only [normSquareResponse, logarithmicSlope] at hresponse
  field_simp [hpositiveDenominator.ne', hresponse, hlapseNonzero, hweightNonzero]
  ring_nf
  field_simp [hresponseNumerator]
  ring

end

end JSPPenrose.CoupledWarp

