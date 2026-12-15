module

public import WeakPenrose.CoupledNormSquareDerivative

/-!
The canonical norm-square height has a continuous first derivative on a
closed coordinate side when its value and norm-square inputs are C1.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Set
open scoped ContDiff Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem contDiffWithinAt_one_height_of_normSquare_equation
    (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ time, 0 < lapse time) (hmonotone : Monotone lapse)
    (height value normSq : X → ℝ) {region : Set X} {point : X} (hpoint : point ∈ region)
    (hvalue : ContDiffWithinAt ℝ 1 value region point)
    (hnorm : ContDiffWithinAt ℝ 1 normSq region point)
    (hnonnegative : ∀ᶠ other in 𝓝[region] point, 0 ≤ normSq other)
    (hequation : ∀ᶠ other in 𝓝[region] point,
      heightResidual lapse (normSq other) (height other) = value other) :
    ContDiffWithinAt ℝ 1 height region point := by
  let parameter : X → ℝ × ℝ := fun other => (value other, normSq other)
  let base : (ℝ × ℝ) × ℝ := (parameter point, height point)
  have hparameter : ContDiffWithinAt ℝ 1 parameter region point := hvalue.prodMk hnorm
  have hbasePositive : 0 < 1 + lapse base.2 ^ 2 * base.1.2 := by
    have hnonnegativePoint := hnonnegative.self_of_nhdsWithin hpoint
    dsimp only [base, parameter]
    positivity
  have hzero : normSquareResidual lapse base = 0 :=
    sub_eq_zero.mpr (hequation.self_of_nhdsWithin hpoint)
  have hvertical : fderiv ℝ (normSquareResidual lapse) base (0, 1) =
      normSquareResponse lapse (height point) (normSq point) / 4 := by
    simpa only [base, parameter, Prod.fst_zero, Prod.snd_zero, mul_one,
      mul_zero, add_zero, sub_zero] using
      fderiv_normSquareResidual_apply lapse hlapse hpositive base (0, 1) hbasePositive
  have hverticalNonzero : fderiv ℝ (normSquareResidual lapse) base (0, 1) ≠ 0 := by
    rw [hvertical]
    exact div_ne_zero (normSquareResponse_pos lapse hpositive hmonotone
      (height point) (normSq point) (hnonnegative.self_of_nhdsWithin hpoint)).ne' (by norm_num)
  obtain ⟨localHeight, neighborhood, ambientNeighborhood, hopen, hparameterPoint,
      _hambientOpen, _hbase, _hsubset, hsmooth, _hcenter, hlocalEquation,
      _hunique, _hderivative⟩ :=
    exists_smooth_implicit_height (normSquareResidual lapse) (normSquareDomain lapse)
      (normSquareDomain_isOpen lapse hlapse.continuous) (normSquareResidual_smooth lapse hlapse)
      base hbasePositive hverticalNonzero
  have hnearParameter : ∀ᶠ other in 𝓝[region] point, parameter other ∈ neighborhood :=
    hparameter.continuousWithinAt.preimage_mem_nhdsWithin (hopen.mem_nhds hparameterPoint)
  have hequal : height =ᶠ[𝓝[region] point] localHeight ∘ parameter := by
    filter_upwards [hnearParameter, hnonnegative, hequation] with other hother hnormOther hheightOther
    have hlocal := (hlocalEquation (parameter other) hother).2
    rw [hzero] at hlocal
    have hlocalValue : heightResidual lapse (normSq other) (localHeight (parameter other)) =
        value other := sub_eq_zero.mp hlocal
    exact (heightResidual_strictMono lapse (fun time => (hpositive time).le) hmonotone
      hnormOther).injective (hheightOther.trans hlocalValue.symm)
  have hlocalSmooth : ContDiffAt ℝ 1 localHeight (parameter point) :=
    ((hsmooth (parameter point) hparameterPoint).contDiffAt (hopen.mem_nhds hparameterPoint)).of_le
      (by simp)
  exact (hlocalSmooth.comp_contDiffWithinAt point hparameter).congr_of_eventuallyEq_of_mem hequal hpoint

theorem hasFDerivWithinAt_height_of_normSquare_equation
    (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ time, 0 < lapse time) (hmonotone : Monotone lapse)
    (height value normSq : X → ℝ) {region : Set X} {point : X} (hpoint : point ∈ region)
    (hvalue : DifferentiableWithinAt ℝ value region point)
    (hnorm : DifferentiableWithinAt ℝ normSq region point)
    (hnonnegative : ∀ᶠ other in 𝓝[region] point, 0 ≤ normSq other)
    (hequation : ∀ᶠ other in 𝓝[region] point,
      heightResidual lapse (normSq other) (height other) = value other) :
    HasFDerivWithinAt height
      ((normSquareResponse lapse (height point) (normSq point))⁻¹ •
        ((4 : ℝ) • fderivWithin ℝ value region point -
          (lapse (height point) ^ 2 / (2 * (1 + lapse (height point) ^ 2 * normSq point))) •
            fderivWithin ℝ normSq region point)) region point := by
  let parameter : X → ℝ × ℝ := fun other => (value other, normSq other)
  let base : (ℝ × ℝ) × ℝ := (parameter point, height point)
  have hbasePositive : 0 < 1 + lapse base.2 ^ 2 * base.1.2 := by
    have hnonnegativePoint := hnonnegative.self_of_nhdsWithin hpoint
    dsimp only [base, parameter]
    positivity
  have hzero : normSquareResidual lapse base = 0 :=
    sub_eq_zero.mpr (hequation.self_of_nhdsWithin hpoint)
  have hvertical : fderiv ℝ (normSquareResidual lapse) base (0, 1) =
      normSquareResponse lapse (height point) (normSq point) / 4 := by
    simpa only [base, parameter, Prod.fst_zero, Prod.snd_zero, mul_one,
      mul_zero, add_zero, sub_zero] using
      fderiv_normSquareResidual_apply lapse hlapse hpositive base (0, 1) hbasePositive
  have hresponse := normSquareResponse_pos lapse hpositive hmonotone
    (height point) (normSq point) (hnonnegative.self_of_nhdsWithin hpoint)
  have hverticalNonzero : fderiv ℝ (normSquareResidual lapse) base (0, 1) ≠ 0 := by
    rw [hvertical]
    exact div_ne_zero hresponse.ne' (by norm_num)
  obtain ⟨localHeight, neighborhood, ambientNeighborhood, hopen, hparameterPoint,
      _hambientOpen, _hbase, _hsubset, _hsmooth, _hcenter, hlocalEquation,
      _hunique, hderivative⟩ :=
    exists_smooth_implicit_height (normSquareResidual lapse) (normSquareDomain lapse)
      (normSquareDomain_isOpen lapse hlapse.continuous) (normSquareResidual_smooth lapse hlapse)
      base hbasePositive hverticalNonzero
  have hnearParameter : ∀ᶠ other in 𝓝[region] point, parameter other ∈ neighborhood :=
    (hvalue.continuousWithinAt.prodMk hnorm.continuousWithinAt).preimage_mem_nhdsWithin
      (hopen.mem_nhds hparameterPoint)
  have hequal : height =ᶠ[𝓝[region] point] localHeight ∘ parameter := by
    filter_upwards [hnearParameter, hnonnegative, hequation] with other hother hnormOther hheightOther
    have hlocal := (hlocalEquation (parameter other) hother).2
    rw [hzero] at hlocal
    have hlocalValue : heightResidual lapse (normSq other) (localHeight (parameter other)) =
        value other := sub_eq_zero.mp hlocal
    exact (heightResidual_strictMono lapse (fun time => (hpositive time).le) hmonotone
      hnormOther).injective (hheightOther.trans hlocalValue.symm)
  have hcomposition := hderivative.comp_hasFDerivWithinAt point
    (hvalue.hasFDerivWithinAt.prodMk hnorm.hasFDerivWithinAt)
  apply (hcomposition.congr_of_eventuallyEq hequal (hequal.self_of_nhdsWithin hpoint)).congr_fderiv
  apply ContinuousLinearMap.ext
  intro direction
  change -(fderiv ℝ (normSquareResidual lapse) base (0, 1))⁻¹ *
      fderiv ℝ (normSquareResidual lapse) base
        ((fderivWithin ℝ value region point direction, fderivWithin ℝ normSq region point direction), 0) =
    (normSquareResponse lapse (height point) (normSq point))⁻¹ *
      (4 * fderivWithin ℝ value region point direction -
        (lapse (height point) ^ 2 / (2 * (1 + lapse (height point) ^ 2 * normSq point))) *
          fderivWithin ℝ normSq region point direction)
  rw [hvertical, fderiv_normSquareResidual_apply lapse hlapse hpositive _ _ hbasePositive]
  dsimp only [base, parameter]
  simp only [mul_zero, zero_add]
  field_simp [hresponse.ne', hbasePositive.ne']
  ring

theorem continuousOn_height_covector_of_normSquare_equation
    (lapse : ℝ → ℝ) (hlapse : ContDiff ℝ ∞ lapse)
    (hpositive : ∀ time, 0 < lapse time) (hmonotone : Monotone lapse)
    (height value normSq : X → ℝ) {region : Set X} (hunique : UniqueDiffOn ℝ region)
    (hvalue : ContDiffOn ℝ 1 value region) (hnorm : ContDiffOn ℝ 1 normSq region)
    (hnonnegative : ∀ point ∈ region, 0 ≤ normSq point)
    (hequation : ∀ point ∈ region, heightResidual lapse (normSq point) (height point) = value point) :
    ContinuousOn (fderivWithin ℝ height region) region := by
  have hheight : ContDiffOn ℝ 1 height region := fun point hp =>
    contDiffWithinAt_one_height_of_normSquare_equation lapse hlapse hpositive hmonotone
      height value normSq hp (hvalue point hp) (hnorm point hp)
      (Filter.eventually_of_mem self_mem_nhdsWithin hnonnegative)
      (Filter.eventually_of_mem self_mem_nhdsWithin hequation)
  exact hheight.continuousOn_fderivWithin hunique (by norm_num)

end

end JSPPenrose.CoupledWarp

