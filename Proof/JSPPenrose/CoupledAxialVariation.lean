module

public import JSPPenrose.CoupledNormSquareDerivative
public import SharedPhysicalAxial
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Tactic.FunProp

/-!
Variation of the actual coupled axial coefficient along a curve.
The constants are uniform in the positive squared norm. The implicit
height is differentiated from its residual equation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Set
open scoped ContDiff Topology

example (lapse : ℝ → ℝ) (height normSq : ℝ) :
    normSquareAxialCoefficient lapse height normSq = 4 / ((1 + lapse height ^ 2 * normSq) * normSquareResponse lapse height normSq) := rfl

def axialVariationFactors (point : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  let slope := point.1
  let slopeDerivative := point.2.1
  let fraction := point.2.2
  let response := 4 + slope * fraction
  (-8 * slope * fraction / response -
      (4 * slopeDerivative * fraction + 8 * slope ^ 2 * fraction * (1 - fraction)) / response ^ 2,
    -4 * fraction / response + slopeDerivative * fraction ^ 2 / (2 * response ^ 2) -
      4 * slope * fraction * (1 - fraction) / response ^ 2)

theorem normSquareAxialCoefficient_zero (lapse : ℝ → ℝ) (height : ℝ) :
    normSquareAxialCoefficient lapse height 0 = 1 := by
  norm_num [normSquareAxialCoefficient, normSquareResponse]

private theorem logarithmicSlope_smooth (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) : ContDiff ℝ ∞ (logarithmicSlope lapse) := by
  have hderivative : ContDiff ℝ ∞ (deriv lapse) := (contDiff_infty_iff_deriv.mp hlapse).2
  exact hderivative.div hlapse (fun height => (hpositive height).ne')

theorem hasDerivAt_normSquareAxialCoefficient
    (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height value normSq : ℝ → ℝ) (point valueDerivative normDerivative : ℝ)
    (hvalue : HasDerivAt value valueDerivative point)
    (hnorm : HasDerivAt normSq normDerivative point) (hnormPositive : 0 < normSq point)
    (hequation : ∀ᶠ other in 𝓝 point,
      heightResidual lapse (normSq other) (height other) = value other) :
    let actualHeight := height point
    let slope := logarithmicSlope lapse actualHeight
    let slopeDerivative := deriv (logarithmicSlope lapse) actualHeight
    let fraction := 1 - (1 + lapse actualHeight ^ 2 * normSq point)⁻¹
    let factors := axialVariationFactors (slope, slopeDerivative, fraction)
    HasDerivAt (fun other => normSquareAxialCoefficient lapse (height other) (normSq other))
      (normSquareAxialCoefficient lapse actualHeight (normSq point) *
        (factors.1 * valueDerivative + factors.2 * (normDerivative / normSq point))) point := by
  let actualHeight := height point
  let lapseValue := lapse actualHeight
  let slope := logarithmicSlope lapse actualHeight
  let slopeDerivative := deriv (logarithmicSlope lapse) actualHeight
  let denominator := 1 + lapseValue ^ 2 * normSq point
  let fraction := 1 - denominator⁻¹
  let response := 4 + slope * fraction
  let heightDerivative := (4 * valueDerivative - lapseValue ^ 2 / (2 * denominator) * normDerivative) / response
  have hdenominator : 0 < denominator := by dsimp only [denominator]; positivity
  have hresponse : 0 < response :=
    normSquareResponse_pos lapse hpositive hmonotone actualHeight (normSq point) hnormPositive.le
  have hnormNear : ∀ᶠ other in 𝓝 point, 0 ≤ normSq other := by
    filter_upwards [hnorm.continuousAt (lt_mem_nhds hnormPositive)] with other hother
    exact hother.le
  have hheightF := hasFDerivAt_height_of_normSquare_equation lapse hlapse hpositive hmonotone
    height value normSq hvalue.differentiableAt hnorm.differentiableAt hnormNear hequation
  have hheight : HasDerivAt height heightDerivative point := by
    apply hheightF.hasDerivAt.congr_deriv
    have four : ((4 : ℕ) • fderiv ℝ value point) (1 : ℝ) = 4*valueDerivative := by
      let F := fderiv ℝ value point
      have expand : (4:ℕ) • F = F + F + F + F := by abel
      change ((4:ℕ) • F) 1 = _
      rw [expand]
      simp only [ContinuousLinearMap.add_apply, F, fderiv_apply_one_eq_deriv, hvalue.deriv]
      ring
    change response⁻¹ * (((4:ℕ) • fderiv ℝ value point) 1 -
      lapseValue^2/(2*denominator) * (fderiv ℝ normSq point) 1) = heightDerivative
    rw [four,fderiv_apply_one_eq_deriv,hnorm.deriv]
    dsimp only [heightDerivative]
    ring
  have hlapseDerivative := ((hlapse.differentiable (by simp) actualHeight).hasDerivAt).comp point hheight
  have hslopeDerivative :=
    (((logarithmicSlope_smooth lapse hlapse hpositive).differentiable (by simp) actualHeight).hasDerivAt).comp
      point hheight
  have hdenominatorDerivative := ((hlapseDerivative.pow 2).mul hnorm).const_add 1
  have hinverse := (hasDerivAt_inv hdenominator.ne').comp point hdenominatorDerivative
  have hfraction := hinverse.const_sub 1
  have hresponseDerivative := (hslopeDerivative.mul hfraction).const_add 4
  have hproduct := hdenominatorDerivative.mul hresponseDerivative
  have hcoefficient := (hasDerivAt_const point (4 : ℝ)).fun_div hproduct
    (mul_ne_zero hdenominator.ne' hresponse.ne')
  change HasDerivAt (fun other => normSquareAxialCoefficient lapse (height other) (normSq other)) _ point
    at hcoefficient
  apply hcoefficient.congr_deriv
  have hdlapse : deriv lapse actualHeight = slope * lapseValue := by
    dsimp only [slope, logarithmicSlope, lapseValue]
    field_simp [(hpositive actualHeight).ne']
  simp only [Function.comp_apply, nsmul_eq_mul, Nat.cast_ofNat, pow_one]
  rw [hdlapse]
  simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, Nat.reduceSub, pow_one]
  let u := normDerivative/normSq point
  let m := 2*slope*heightDerivative+u
  let dD := 2*lapseValue*(slope*lapseValue*heightDerivative)*normSq point+lapseValue^2*normDerivative
  have scaled : denominator*fraction = lapseValue^2*normSq point := by
    dsimp only [fraction]
    rw [mul_sub,mul_one,mul_inv_cancel₀ hdenominator.ne']
    dsimp only [denominator]
    ring
  have ratio : fraction = lapseValue^2*normSq point/denominator :=
    (eq_div_iff hdenominator.ne').mpr ((mul_comm _ _).trans scaled)
  have ht : heightDerivative = (4*valueDerivative-fraction*u/2)/response := by
    dsimp only [heightDerivative,u]
    rw [ratio]
    congr 1
    field_simp [hdenominator.ne',hnormPositive.ne'] <;> ring
  have dscaled : dD = denominator*fraction*m := by
    rw [scaled]
    dsimp only [dD,m,u]
    field_simp [hnormPositive.ne'] <;> ring
  have df : -(-(denominator^2)⁻¹ * (denominator*fraction*m)) = fraction*(1-fraction)*m := by
    rw [show 1-fraction=denominator⁻¹ by dsimp only [fraction]; ring]
    field_simp [hdenominator.ne'] <;> ring
  change (0*(denominator*response)-4*(dD*response + denominator*
      (slopeDerivative*heightDerivative*fraction+slope * -(-(denominator^2)⁻¹*dD)))) /
      (denominator*response)^2 = (4/(denominator*response)) *
      ((axialVariationFactors (slope,slopeDerivative,fraction)).1*valueDerivative+
       (axialVariationFactors (slope,slopeDerivative,fraction)).2*u)
  rw [dscaled,df]
  dsimp only [axialVariationFactors,m]
  rw [ht]
  simp only [show 4+slope*fraction=response from rfl]
  field_simp [hdenominator.ne',hresponse.ne']
  dsimp only [response]
  ring

theorem exists_axialVariationFactors_bound (slopeBound derivativeBound : ℝ)
    (hslopeBound : 0 ≤ slopeBound) (hderivativeBound : 0 ≤ derivativeBound) :
    ∃ constant > 0, ∀ slope slopeDerivative fraction : ℝ,
      0 ≤ slope → slope ≤ slopeBound → |slopeDerivative| ≤ derivativeBound →
      0 ≤ fraction → fraction ≤ 1 →
      |(axialVariationFactors (slope, slopeDerivative, fraction)).1| ≤ constant ∧
      |(axialVariationFactors (slope, slopeDerivative, fraction)).2| ≤ constant := by
  let parameters : Set (ℝ × ℝ × ℝ) :=
    Icc (0 : ℝ) slopeBound ×ˢ (Icc (-derivativeBound) derivativeBound ×ˢ Icc (0 : ℝ) 1)
  have hcompact : IsCompact parameters := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcontinuous : ContinuousOn axialVariationFactors parameters := by
    intro point hpoint
    have hresponse : 0 < 4 + point.1 * point.2.2 := by
      have hnonnegative := mul_nonneg hpoint.1.1 hpoint.2.2.1
      linarith
    have hsquare : (4 + point.1 * point.2.2) ^ 2 ≠ 0 := pow_ne_zero 2 hresponse.ne'
    have htwice : 2 * (4 + point.1 * point.2.2) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hsquare
    unfold axialVariationFactors
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := first | exact hresponse.ne' | exact hsquare | exact htwice | positivity)
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hcontinuous
  refine ⟨max bound 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro slope slopeDerivative fraction hslope hslopeUpper hderivative hfraction hfractionUpper
  have hmem : (slope, slopeDerivative, fraction) ∈ parameters :=
    ⟨⟨hslope, hslopeUpper⟩, ⟨abs_le.mp hderivative, ⟨hfraction, hfractionUpper⟩⟩⟩
  have h := (hbound _ hmem).trans (le_max_left bound (1:ℝ))
  simp only [Prod.norm_def, Real.norm_eq_abs] at h
  exact max_le_iff.mp h

theorem exists_normSquareAxial_derivative_bound
    (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (slopeBound derivativeBound : ℝ) (hslopeBound : 0 ≤ slopeBound)
    (hderivativeBound : 0 ≤ derivativeBound)
    (hslope : ∀ height, logarithmicSlope lapse height ≤ slopeBound)
    (hderivative : ∀ height, |deriv (logarithmicSlope lapse) height| ≤ derivativeBound) :
    ∃ constant > 0, ∀ height value normSq : ℝ → ℝ, ∀ point valueDerivative normDerivative : ℝ,
      HasDerivAt value valueDerivative point → HasDerivAt normSq normDerivative point →
      0 < normSq point →
      (∀ᶠ other in 𝓝 point, heightResidual lapse (normSq other) (height other) = value other) →
      |deriv (fun other => normSquareAxialCoefficient lapse (height other) (normSq other)) point| ≤
        constant * (|valueDerivative| + |normDerivative| / normSq point) := by
  obtain ⟨constant, hconstant, hbound⟩ :=
    exists_axialVariationFactors_bound slopeBound derivativeBound hslopeBound hderivativeBound
  refine ⟨constant, hconstant, ?_⟩
  intro height value normSq point valueDerivative normDerivative hvalue hnorm hnormPositive hequation
  let denominator := 1 + lapse (height point) ^ 2 * normSq point
  let fraction := 1 - denominator⁻¹
  let response := normSquareResponse lapse (height point) (normSq point)
  let coefficient := normSquareAxialCoefficient lapse (height point) (normSq point)
  let factors := axialVariationFactors
    (logarithmicSlope lapse (height point), deriv (logarithmicSlope lapse) (height point), fraction)
  have hdenominator : 1 ≤ denominator := by
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hnormPositive.le)
  have hfraction : 0 ≤ fraction :=
    sub_nonneg.mpr ((inv_le_one₀ (lt_of_lt_of_le zero_lt_one hdenominator)).mpr hdenominator)
  have hfractionUpper : fraction ≤ 1 := sub_le_self _ (inv_nonneg.mpr (zero_le_one.trans hdenominator))
  have hresponse : 4 ≤ response := by
    have hnonnegative := mul_nonneg (logarithmicSlope_nonneg lapse hpositive hmonotone (height point)) hfraction
    change 4 ≤ 4 + logarithmicSlope lapse (height point) * fraction
    linarith
  have hcoefficientPositive : 0 < coefficient := by
    exact div_pos (by norm_num) (mul_pos (lt_of_lt_of_le zero_lt_one hdenominator)
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hresponse))
  have hcoefficientUpper : coefficient ≤ 1 := by
    apply (div_le_one (mul_pos (lt_of_lt_of_le zero_lt_one hdenominator)
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hresponse))).mpr
    nlinarith [hdenominator, hresponse]
  have hfactors : |factors.1| ≤ constant ∧ |factors.2| ≤ constant :=
    hbound _ _ fraction (logarithmicSlope_nonneg lapse hpositive hmonotone (height point))
      (hslope _) (hderivative _) hfraction hfractionUpper
  have hfirst : coefficient * |factors.1| ≤ constant :=
    (mul_le_mul_of_nonneg_left hfactors.1 hcoefficientPositive.le).trans
      (mul_le_of_le_one_left hconstant.le hcoefficientUpper)
  have hsecond : coefficient * |factors.2| ≤ constant :=
    (mul_le_mul_of_nonneg_left hfactors.2 hcoefficientPositive.le).trans
      (mul_le_of_le_one_left hconstant.le hcoefficientUpper)
  have hactual := hasDerivAt_normSquareAxialCoefficient lapse hlapse hpositive hmonotone
    height value normSq point valueDerivative normDerivative hvalue hnorm hnormPositive hequation
  rw [hactual.deriv]
  change |coefficient * (factors.1 * valueDerivative + factors.2 * (normDerivative / normSq point))| ≤ _
  calc
    _ ≤ coefficient * (|factors.1| * |valueDerivative| + |factors.2| * (|normDerivative| / normSq point)) := by
      rw [abs_mul, abs_of_pos hcoefficientPositive]
      apply mul_le_mul_of_nonneg_left _ hcoefficientPositive.le
      simpa only [abs_mul, abs_div, abs_of_pos hnormPositive] using
        abs_add_le (factors.1 * valueDerivative) (factors.2 * (normDerivative / normSq point))
    _ = coefficient * |factors.1| * |valueDerivative| +
        coefficient * |factors.2| * (|normDerivative| / normSq point) := by ring
    _ ≤ constant * |valueDerivative| + constant * (|normDerivative| / normSq point) :=
      add_le_add (mul_le_mul_of_nonneg_right hfirst (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hsecond (div_nonneg (abs_nonneg _) hnormPositive.le))
    _ = _ := by ring

end

end JSPPenrose.CoupledWarp
