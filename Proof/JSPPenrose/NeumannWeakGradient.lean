module

public import JSPPenrose.NeumannReflection
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
The even reflection has the expected weak gradient across the flat interface.
The pointwise derivative is only asserted off the interface. Its vanishing
Lebesgue measure and Lipschitz integration by parts determine the weak gradient.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology NNReal

namespace JSPPenrose.NeumannReflection

variable {dimension : ℕ}

theorem evenExtension_eq_comp_fold (normal : Fin dimension)
    (function : CoordinateSpace dimension → ℝ) :
    evenExtension normal function = function ∘ foldUpper normal := by
  funext point
  by_cases hpoint : 0 ≤ point normal
  · simp [evenExtension, signedExtension, foldUpper, hpoint]
  · simp [evenExtension, signedExtension, foldUpper, hpoint]

theorem foldUpper_lipschitzWith (normal : Fin dimension) :
    LipschitzWith 1 (foldUpper normal) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro first second
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    norm_foldUpper_sub_le normal first second

theorem evenExtension_lipschitzWith (normal : Fin dimension)
    {function : CoordinateSpace dimension → ℝ} {constant : ℝ≥0}
    (hlipschitz : ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |function first - function second| ≤ constant * ‖first - second‖) :
    LipschitzWith constant (evenExtension normal function) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro first second
  simpa only [dist_eq_norm, Real.norm_eq_abs] using
    evenExtension_lipschitz normal function constant constant.coe_nonneg
      hlipschitz first second

theorem evenExtension_locallyLipschitz (normal : Fin dimension)
    {function : CoordinateSpace dimension → ℝ} (hfunction : ContDiff ℝ 1 function) :
    LocallyLipschitz (evenExtension normal function) := by
  rw [evenExtension_eq_comp_fold]
  exact hfunction.locallyLipschitz.comp (foldUpper_lipschitzWith normal).locallyLipschitz

theorem hasFDerivAt_evenExtension_of_pos (normal : Fin dimension)
    {function : CoordinateSpace dimension → ℝ} {point : CoordinateSpace dimension}
    (hfunction : DifferentiableAt ℝ function point) (hpoint : 0 < point normal) :
    HasFDerivAt (evenExtension normal function) (fderiv ℝ function point) point := by
  apply hfunction.hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous).mem_nhds
    hpoint] with other hother
  exact signedExtension_of_nonneg normal 1 function hother.le

theorem hasFDerivAt_evenExtension_of_neg (normal : Fin dimension)
    {function : CoordinateSpace dimension → ℝ} {point : CoordinateSpace dimension}
    (hfunction : DifferentiableAt ℝ function (reflection normal point))
    (hpoint : point normal < 0) :
    HasFDerivAt (evenExtension normal function)
      ((fderiv ℝ function (reflection normal point)).comp
        (reflection normal).toContinuousLinearEquiv.toContinuousLinearMap) point := by
  apply (hfunction.hasFDerivAt.comp point
    (reflection normal).toContinuousLinearEquiv.hasFDerivAt).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt (EuclideanSpace.proj normal).continuous continuous_const).mem_nhds
    hpoint] with other hother
  simp only [evenExtension, signedExtension_of_neg normal 1 function hother, one_mul,
    Function.comp_apply]

theorem partialDerivative_evenExtension_of_ne (normal index : Fin dimension)
    {function : CoordinateSpace dimension → ℝ}
    (hfunction : ∀ point, 0 < point normal → DifferentiableAt ℝ function point)
    {point : CoordinateSpace dimension} (hpoint : point normal ≠ 0) :
    partialDerivative index (evenExtension normal function) point =
      gradientExtension normal (fun coordinate => partialDerivative coordinate function) index point := by
  rcases lt_or_gt_of_ne hpoint with hnegative | hpositive
  · have hreflected : 0 < reflection normal point normal := by
      rw [reflection_apply_normal]
      linarith
    have hdirection : reflection normal (EuclideanSpace.single index (1 : ℝ)) =
        reflectionSign normal index • EuclideanSpace.single index (1 : ℝ) := by
      ext other
      rw [reflection_apply]
      by_cases hequal : other = index
      · subst hequal
        simp
      · simp [hequal]
    rw [partialDerivative, (hasFDerivAt_evenExtension_of_neg normal
      (hfunction _ hreflected) hnegative).fderiv]
    change fderiv ℝ function (reflection normal point)
      (reflection normal (EuclideanSpace.single index 1)) = _
    rw [hdirection, map_smul]
    simp only [gradientExtension, signedExtension_of_neg normal
      (reflectionSign normal index) (partialDerivative index function) hnegative,
      partialDerivative, smul_eq_mul]
  · rw [partialDerivative,
      (hasFDerivAt_evenExtension_of_pos normal (hfunction _ hpositive) hpositive).fderiv]
    simp only [gradientExtension, signedExtension_of_nonneg normal
      (reflectionSign normal index) (partialDerivative index function) hpositive.le,
      partialDerivative]

theorem ae_hasFDerivAt_evenExtension (normal : Fin dimension)
    {function : CoordinateSpace dimension → ℝ}
    (hfunction : ∀ point, 0 < point normal → DifferentiableAt ℝ function point) :
    ∀ᵐ point ∂volume, HasFDerivAt (evenExtension normal function)
      (if 0 ≤ point normal then fderiv ℝ function point
       else (fderiv ℝ function (reflection normal point)).comp
         (reflection normal).toContinuousLinearEquiv.toContinuousLinearMap) point := by
  have hnonzero : ∀ᵐ point : CoordinateSpace dimension ∂volume, point normal ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using volume_interface normal
  filter_upwards [hnonzero] with point hpoint
  rcases lt_or_gt_of_ne hpoint with hnegative | hpositive
  · rw [ite_eq_right (not_le.mpr hnegative)]
    apply hasFDerivAt_evenExtension_of_neg normal _ hnegative
    apply hfunction
    rw [reflection_apply_normal]
    linarith
  · rw [ite_eq_left hpositive.le]
    exact hasFDerivAt_evenExtension_of_pos normal (hfunction _ hpositive) hpositive

theorem ae_lineDeriv_evenExtension (normal : Fin dimension)
    {function : CoordinateSpace dimension → ℝ}
    (hfunction : ∀ point, 0 < point normal → DifferentiableAt ℝ function point) :
    ∀ᵐ point ∂volume, ∀ index : Fin dimension,
      lineDeriv ℝ (evenExtension normal function) point (EuclideanSpace.single index 1) =
        gradientExtension normal (fun coordinate => partialDerivative coordinate function) index point := by
  have hnonzero : ∀ᵐ point : CoordinateSpace dimension ∂volume, point normal ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using volume_interface normal
  filter_upwards [hnonzero, ae_hasFDerivAt_evenExtension normal hfunction] with point hpoint hderivative index
  rw [hderivative.differentiableAt.lineDeriv_eq_fderiv]
  exact partialDerivative_evenExtension_of_ne normal index hfunction hpoint

theorem integral_evenExtension_test_of_lipschitz (normal index : Fin dimension)
    {function : CoordinateSpace dimension → ℝ} {constant : ℝ≥0}
    (hfunction : ∀ point, 0 < point normal → DifferentiableAt ℝ function point)
    (hlipschitz : ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |function first - function second| ≤ constant * ‖first - second‖)
    {test : CoordinateSpace dimension → ℝ}
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test) :
    Integrable (fun point => gradientExtension normal
      (fun coordinate => partialDerivative coordinate function) index point * test point) volume ∧
    Integrable (fun point => evenExtension normal function point * partialDerivative index test point) volume ∧
    (∫ point, gradientExtension normal
      (fun coordinate => partialDerivative coordinate function) index point * test point) =
      -(∫ point, evenExtension normal function point * partialDerivative index test point) := by
  have heven : LipschitzWith constant (evenExtension normal function) :=
    evenExtension_lipschitzWith normal hlipschitz
  obtain ⟨testConstant, htestLipschitz⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hsupport htest one_ne_zero
  have hline := ae_lineDeriv_evenExtension normal hfunction
  have hgradientIntegral : Integrable (fun point => gradientExtension normal
      (fun coordinate => partialDerivative coordinate function) index point * test point) volume := by
    have hintegral := (heven.locallyIntegrable_lineDeriv (μ := volume)
      (EuclideanSpace.single index 1)).integrable_smul_right_of_hasCompactSupport
        htest.continuous hsupport
    change Integrable (fun point => lineDeriv ℝ (evenExtension normal function) point
      (EuclideanSpace.single index 1) * test point) volume at hintegral
    apply hintegral.congr
    filter_upwards [hline] with point hpoint
    simpa only [smul_eq_mul] using congrArg (fun value : ℝ => value * test point) (hpoint index)
  have hpartialContinuous : Continuous (partialDerivative index test) :=
    (htest.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpartialSupport : HasCompactSupport (partialDerivative index test) :=
    hsupport.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single index 1)
  have htestIntegral : Integrable
      (fun point => evenExtension normal function point * partialDerivative index test point) volume :=
    (heven.continuous.mul hpartialContinuous).integrable_of_hasCompactSupport hpartialSupport.mul_left
  refine ⟨hgradientIntegral, htestIntegral, ?_⟩
  have htestLine (point : CoordinateSpace dimension) :
      lineDeriv ℝ test point (-EuclideanSpace.single index 1) = -partialDerivative index test point := by
    rw [(htest.differentiable one_ne_zero point).lineDeriv_eq_fderiv]
    simp only [map_neg, partialDerivative]
  calc
    (∫ point, gradientExtension normal
        (fun coordinate => partialDerivative coordinate function) index point * test point) =
        ∫ point, lineDeriv ℝ (evenExtension normal function) point
          (EuclideanSpace.single index 1) * test point := by
      apply integral_congr_ae
      filter_upwards [hline] with point hpoint
      rw [hpoint index]
    _ = ∫ point, lineDeriv ℝ test point (-EuclideanSpace.single index 1) *
          evenExtension normal function point :=
      heven.integral_lineDeriv_mul_eq htestLipschitz hsupport (EuclideanSpace.single index 1)
    _ = -(∫ point, evenExtension normal function point * partialDerivative index test point) := by
      simp_rw [htestLine, neg_mul]
      rw [integral_neg]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun point => mul_comm _ _

theorem integral_evenExtension_test (normal index : Fin dimension)
    {function : CoordinateSpace dimension → ℝ} (hfunction : ContDiff ℝ 1 function)
    {test : CoordinateSpace dimension → ℝ}
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test) :
    Integrable (fun point => gradientExtension normal
      (fun coordinate => partialDerivative coordinate function) index point * test point) volume ∧
    Integrable (fun point => evenExtension normal function point * partialDerivative index test point) volume ∧
    (∫ point, gradientExtension normal
      (fun coordinate => partialDerivative coordinate function) index point * test point) =
      -(∫ point, evenExtension normal function point * partialDerivative index test point) := by
  obtain ⟨radius, hradius, hbound⟩ := hsupport.isBounded.exists_pos_norm_lt
  let cutoff : ContDiffBump (0 : CoordinateSpace dimension) :=
    { rIn := radius, rOut := radius + 1, rIn_pos := hradius,
      rIn_lt_rOut := by linarith }
  let localized : CoordinateSpace dimension → ℝ := fun point => cutoff point * function point
  have hlocalized : ContDiff ℝ 1 localized := cutoff.contDiff.mul hfunction
  have hlocalizedSupport : HasCompactSupport localized := cutoff.hasCompactSupport.mul_right
  obtain ⟨constant, hlocalizedLipschitz⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hlocalizedSupport hlocalized one_ne_zero
  have hresult := integral_evenExtension_test_of_lipschitz normal index
    (fun point _ => hlocalized.differentiable one_ne_zero point)
    (fun first _ second _ => by
      simpa only [Real.norm_eq_abs, dist_eq_norm] using
        hlocalizedLipschitz.dist_le_mul first second)
    htest hsupport
  have hlocalEqual (point : CoordinateSpace dimension) (hpoint : ‖point‖ < radius) :
      localized =ᶠ[𝓝 point] function := by
    have hball : point ∈ Metric.ball (0 : CoordinateSpace dimension) radius := by
      simpa only [Metric.mem_ball, dist_zero_right] using hpoint
    filter_upwards [cutoff.eventuallyEq_one_of_mem_ball hball] with other hother
    change cutoff other * function other = function other
    simpa only [Pi.one_apply, one_mul] using congrArg (fun value : ℝ => value * function other) hother
  have hvalue (point : CoordinateSpace dimension) (hpoint : point ∈ tsupport test) :
      evenExtension normal localized point = evenExtension normal function point := by
    have hpointNorm := hbound point hpoint
    by_cases hnonnegative : 0 ≤ point normal
    · simp only [evenExtension, signedExtension_of_nonneg normal 1 localized hnonnegative,
        signedExtension_of_nonneg normal 1 function hnonnegative]
      exact (hlocalEqual point hpointNorm).eq_of_nhds
    · have hreflected : ‖reflection normal point‖ < radius := by
        simpa only [(reflection normal).norm_map] using hpointNorm
      simp only [evenExtension,
        signedExtension_of_neg normal 1 localized (lt_of_not_ge hnonnegative),
        signedExtension_of_neg normal 1 function (lt_of_not_ge hnonnegative), one_mul]
      exact (hlocalEqual (reflection normal point) hreflected).eq_of_nhds
  have hgradient (point : CoordinateSpace dimension) (hpoint : point ∈ tsupport test) :
      gradientExtension normal (fun coordinate => partialDerivative coordinate localized) index point =
        gradientExtension normal (fun coordinate => partialDerivative coordinate function) index point := by
    have hpointNorm := hbound point hpoint
    by_cases hnonnegative : 0 ≤ point normal
    · simp only [gradientExtension,
        signedExtension_of_nonneg normal (reflectionSign normal index)
          (partialDerivative index localized) hnonnegative,
        signedExtension_of_nonneg normal (reflectionSign normal index)
          (partialDerivative index function) hnonnegative, partialDerivative]
      rw [(hlocalEqual point hpointNorm).fderiv_eq]
    · have hreflected : ‖reflection normal point‖ < radius := by
        simpa only [(reflection normal).norm_map] using hpointNorm
      simp only [gradientExtension,
        signedExtension_of_neg normal (reflectionSign normal index)
          (partialDerivative index localized) (lt_of_not_ge hnonnegative),
        signedExtension_of_neg normal (reflectionSign normal index)
          (partialDerivative index function) (lt_of_not_ge hnonnegative), partialDerivative]
      rw [(hlocalEqual (reflection normal point) hreflected).fderiv_eq]
  have hleft : (fun point => gradientExtension normal
        (fun coordinate => partialDerivative coordinate localized) index point * test point) =
      fun point => gradientExtension normal
        (fun coordinate => partialDerivative coordinate function) index point * test point := by
    funext point
    by_cases hpoint : point ∈ tsupport test
    · rw [hgradient point hpoint]
    · simp only [image_eq_zero_of_notMem_tsupport hpoint, mul_zero]
  have hright : (fun point => evenExtension normal localized point * partialDerivative index test point) =
      fun point => evenExtension normal function point * partialDerivative index test point := by
    funext point
    by_cases hpoint : point ∈ tsupport test
    · rw [hvalue point hpoint]
    · have hzero : partialDerivative index test point = 0 := by
        unfold partialDerivative
        rw [fderiv_of_notMem_tsupport ℝ hpoint]
        rfl
      simp only [hzero, mul_zero]
  rw [hleft, hright] at hresult
  exact hresult

theorem evenExtension_lipschitzOn_ball (normal : Fin dimension) (radius : ℝ)
    {function : CoordinateSpace dimension → ℝ} {constant : ℝ≥0}
    (hlipschitz : ∀ first ∈ Metric.ball (0 : CoordinateSpace dimension) radius,
      0 ≤ first normal → ∀ second ∈ Metric.ball (0 : CoordinateSpace dimension) radius,
      0 ≤ second normal → |function first - function second| ≤ constant * ‖first - second‖) :
    LipschitzOnWith constant (evenExtension normal function)
      (Metric.ball (0 : CoordinateSpace dimension) radius) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro first hfirst second hsecond
  have hfoldNorm (point : CoordinateSpace dimension) : ‖foldUpper normal point‖ = ‖point‖ := by
    by_cases hpoint : 0 ≤ point normal
    · simp only [foldUpper, ite_eq_left hpoint]
    · simp only [foldUpper, ite_eq_right hpoint, (reflection normal).norm_map]
  have hfirstFold : foldUpper normal first ∈ Metric.ball (0 : CoordinateSpace dimension) radius := by
    simpa only [Metric.mem_ball, dist_zero_right, hfoldNorm] using hfirst
  have hsecondFold : foldUpper normal second ∈ Metric.ball (0 : CoordinateSpace dimension) radius := by
    simpa only [Metric.mem_ball, dist_zero_right, hfoldNorm] using hsecond
  have h := hlipschitz _ hfirstFold (foldUpper_nonneg normal first)
    _ hsecondFold (foldUpper_nonneg normal second)
  simp only [evenExtension_eq_comp_fold, Function.comp_apply, dist_eq_norm, Real.norm_eq_abs]
  exact h.trans (mul_le_mul_of_nonneg_left (norm_foldUpper_sub_le normal first second)
    constant.coe_nonneg)

theorem integral_evenExtension_test_on_ball (normal index : Fin dimension) (radius : ℝ)
    {function : CoordinateSpace dimension → ℝ} {constant : ℝ≥0}
    (hfunction : ∀ point ∈ Metric.ball (0 : CoordinateSpace dimension) radius,
      0 < point normal → DifferentiableAt ℝ function point)
    (hlipschitz : ∀ first ∈ Metric.ball (0 : CoordinateSpace dimension) radius,
      0 ≤ first normal → ∀ second ∈ Metric.ball (0 : CoordinateSpace dimension) radius,
      0 ≤ second normal → |function first - function second| ≤ constant * ‖first - second‖)
    {test : CoordinateSpace dimension → ℝ}
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (htestBall : tsupport test ⊆ Metric.ball (0 : CoordinateSpace dimension) radius) :
    Integrable (fun point => gradientExtension normal
      (fun coordinate => partialDerivative coordinate function) index point * test point) volume ∧
    Integrable (fun point => evenExtension normal function point * partialDerivative index test point) volume ∧
    (∫ point, gradientExtension normal
      (fun coordinate => partialDerivative coordinate function) index point * test point) =
      -(∫ point, evenExtension normal function point * partialDerivative index test point) := by
  obtain ⟨extension, hextension, hequal⟩ :=
    (evenExtension_lipschitzOn_ball normal radius hlipschitz).extend_real
  have hnonzero : ∀ᵐ point : CoordinateSpace dimension ∂volume, point normal ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using volume_interface normal
  have hline (point : CoordinateSpace dimension) (hpoint : point ∈ tsupport test)
      (hnonzero : point normal ≠ 0) :
      lineDeriv ℝ extension point (EuclideanSpace.single index 1) =
        gradientExtension normal (fun coordinate => partialDerivative coordinate function) index point := by
    have hpointBall := htestBall hpoint
    have hgerm : extension =ᶠ[𝓝 point] evenExtension normal function := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hpointBall] with other hother
      exact (hequal hother).symm
    rw [hgerm.lineDeriv_eq]
    rcases lt_or_gt_of_ne hnonzero with hnegative | hpositive
    · have hreflectedBall : reflection normal point ∈
          Metric.ball (0 : CoordinateSpace dimension) radius := by
        simpa only [Metric.mem_ball, dist_zero_right, (reflection normal).norm_map] using hpointBall
      have hreflectedPos : 0 < reflection normal point normal := by
        rw [reflection_apply_normal]
        linarith
      have hderivative := hasFDerivAt_evenExtension_of_neg normal
        (hfunction _ hreflectedBall hreflectedPos) hnegative
      rw [hderivative.differentiableAt.lineDeriv_eq_fderiv, hderivative.fderiv]
      have hdirection : reflection normal (EuclideanSpace.single index (1 : ℝ)) =
          reflectionSign normal index • EuclideanSpace.single index (1 : ℝ) := by
        ext other
        rw [reflection_apply]
        by_cases hequal : other = index
        · subst hequal
          simp
        · simp [hequal]
      change fderiv ℝ function (reflection normal point)
        (reflection normal (EuclideanSpace.single index 1)) = _
      rw [hdirection, map_smul]
      simp only [gradientExtension, signedExtension_of_neg normal
        (reflectionSign normal index) (partialDerivative index function) hnegative,
        partialDerivative, smul_eq_mul]
    · have hderivative := hasFDerivAt_evenExtension_of_pos normal
        (hfunction _ hpointBall hpositive) hpositive
      rw [hderivative.differentiableAt.lineDeriv_eq_fderiv, hderivative.fderiv]
      simp only [gradientExtension, signedExtension_of_nonneg normal
        (reflectionSign normal index) (partialDerivative index function) hpositive.le,
        partialDerivative]
  have hleft : (fun point => lineDeriv ℝ extension point
        (EuclideanSpace.single index 1) * test point) =ᵐ[volume]
      fun point => gradientExtension normal
        (fun coordinate => partialDerivative coordinate function) index point * test point := by
    filter_upwards [hnonzero] with point hpointNonzero
    by_cases hpoint : point ∈ tsupport test
    · rw [hline point hpoint hpointNonzero]
    · simp only [image_eq_zero_of_notMem_tsupport hpoint, mul_zero]
  have hright : (fun point => extension point * partialDerivative index test point) =
      fun point => evenExtension normal function point * partialDerivative index test point := by
    funext point
    by_cases hpoint : point ∈ tsupport test
    · rw [← hequal (htestBall hpoint)]
    · have hzero : partialDerivative index test point = 0 := by
        unfold partialDerivative
        rw [fderiv_of_notMem_tsupport ℝ hpoint]
        rfl
      simp only [hzero, mul_zero]
  have hgradientIntegral := (hextension.locallyIntegrable_lineDeriv (μ := volume)
    (EuclideanSpace.single index 1)).integrable_smul_right_of_hasCompactSupport htest.continuous hsupport
  change Integrable (fun point => lineDeriv ℝ extension point
    (EuclideanSpace.single index 1) * test point) volume at hgradientIntegral
  have hpartialContinuous : Continuous (partialDerivative index test) :=
    (htest.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpartialSupport : HasCompactSupport (partialDerivative index test) :=
    hsupport.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single index 1)
  have htestIntegral : Integrable (fun point => extension point * partialDerivative index test point) volume :=
    (hextension.continuous.mul hpartialContinuous).integrable_of_hasCompactSupport hpartialSupport.mul_left
  refine ⟨hgradientIntegral.congr hleft, by rwa [hright] at htestIntegral, ?_⟩
  obtain ⟨testConstant, htestLipschitz⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hsupport htest one_ne_zero
  have htestLine (point : CoordinateSpace dimension) :
      lineDeriv ℝ test point (-EuclideanSpace.single index 1) = -partialDerivative index test point := by
    rw [(htest.differentiable one_ne_zero point).lineDeriv_eq_fderiv]
    simp only [map_neg, partialDerivative]
  calc
    (∫ point, gradientExtension normal
        (fun coordinate => partialDerivative coordinate function) index point * test point) =
        ∫ point, lineDeriv ℝ extension point (EuclideanSpace.single index 1) * test point :=
      integral_congr_ae hleft.symm
    _ = ∫ point, lineDeriv ℝ test point (-EuclideanSpace.single index 1) * extension point :=
      hextension.integral_lineDeriv_mul_eq htestLipschitz hsupport (EuclideanSpace.single index 1)
    _ = -(∫ point, extension point * partialDerivative index test point) := by
      simp_rw [htestLine, neg_mul]
      rw [integral_neg]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun point => mul_comm _ _
    _ = -(∫ point, evenExtension normal function point * partialDerivative index test point) := by
      rw [hright]

theorem integral_evenExtension_test_of_contDiffOn_halfBall
    (normal index : Fin dimension) (radius : ℝ)
    {function : CoordinateSpace dimension → ℝ}
    (hfunction : ContDiffOn ℝ 1 function
      (Metric.closedBall (0 : CoordinateSpace dimension) radius ∩
        {point | 0 ≤ point normal}))
    {test : CoordinateSpace dimension → ℝ}
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (htestBall : tsupport test ⊆ Metric.ball (0 : CoordinateSpace dimension) radius) :
    Integrable (fun point => gradientExtension normal
      (fun coordinate => partialDerivative coordinate function) index point * test point) volume ∧
    Integrable (fun point => evenExtension normal function point * partialDerivative index test point) volume ∧
    (∫ point, gradientExtension normal
      (fun coordinate => partialDerivative coordinate function) index point * test point) =
      -(∫ point, evenExtension normal function point * partialDerivative index test point) := by
  have hhalfConvex : Convex ℝ {point : CoordinateSpace dimension | 0 ≤ point normal} :=
    (convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj normal).toLinearMap
  have hhalfClosed : IsClosed {point : CoordinateSpace dimension | 0 ≤ point normal} :=
    isClosed_le continuous_const (EuclideanSpace.proj normal).continuous
  obtain ⟨constant, hlipschitz⟩ := hfunction.exists_lipschitzOnWith one_ne_zero
    ((convex_closedBall (0 : CoordinateSpace dimension) radius).inter hhalfConvex)
    ((isCompact_closedBall (0 : CoordinateSpace dimension) radius).inter_right hhalfClosed)
  apply integral_evenExtension_test_on_ball normal index radius
    (constant := constant) _ _ htest hsupport htestBall
  · intro point hpoint hpositive
    have hhalfMem : {other : CoordinateSpace dimension | 0 ≤ other normal} ∈ 𝓝 point := by
      apply Filter.mem_of_superset
        ((isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous).mem_nhds hpositive)
      exact fun _ otherPositive => otherPositive.le
    have hballMem : Metric.closedBall (0 : CoordinateSpace dimension) radius ∈ 𝓝 point :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hpoint) Metric.ball_subset_closedBall
    exact (hfunction.contDiffAt (Filter.inter_mem hballMem hhalfMem)).differentiableAt one_ne_zero
  · intro first hfirst hfirstNonnegative second hsecond hsecondNonnegative
    simpa only [dist_eq_norm, Real.norm_eq_abs] using
      hlipschitz.dist_le_mul first ⟨Metric.ball_subset_closedBall hfirst, hfirstNonnegative⟩
        second ⟨Metric.ball_subset_closedBall hsecond, hsecondNonnegative⟩

end JSPPenrose.NeumannReflection
