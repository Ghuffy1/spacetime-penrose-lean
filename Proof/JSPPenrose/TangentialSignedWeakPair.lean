module

public import JSPPenrose.LocalNormalFourthCoefficientData
public import JSPPenrose.WeakH1EvenExtension

/-!
A signed reflection preserves a bounded tangential weak derivative even
when its values jump across the reflecting hyperplane. The proof cuts
the test function off above a shrinking slab. Its tangential derivative
has no derivative-of-cutoff term.

The half-space cutoff argument follows EllipticPdes/Extension/HalfSpace.lean,
copyright (c) 2026 Alejandro Soto Franco, Apache 2.0, at revision
c47acceaf985f59e1cf3257ffea077a73ea99dae. Here the coefficient itself need
only be bounded. Its product with a compactly supported test is integrable.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal

namespace JSPPenrose.NeumannReflection

open EllipticPdes.Sobolev EllipticPdes.Regularity

variable {dimension : ℕ}

theorem measurable_signedExtension (normal : Fin dimension) (sign : ℝ)
    {function : CoordinateSpace dimension → ℝ} (hfunction : Measurable function) :
    Measurable (signedExtension normal sign function) := by
  exact Measurable.ite
    (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous).measurableSet
    hfunction (measurable_const.mul (hfunction.comp (reflection normal).continuous.measurable))

theorem signedExtension_abs_le (normal : Fin dimension) (sign : ℝ)
    {function : CoordinateSpace dimension → ℝ} {bound : ℝ}
    (hbound : ∀ point, |function point| ≤ bound) (point : CoordinateSpace dimension) :
    |signedExtension normal sign function point| ≤ max 1 |sign| * bound := by
  have hnonnegative : 0 ≤ bound := (abs_nonneg (function point)).trans (hbound point)
  by_cases hpoint : 0 ≤ point normal
  · rw [signedExtension_of_nonneg normal sign function hpoint]
    exact (hbound point).trans (le_mul_of_one_le_left hnonnegative (le_max_left _ _))
  · rw [signedExtension_of_neg normal sign function (lt_of_not_ge hpoint), abs_mul]
    exact (mul_le_mul_of_nonneg_left (hbound _) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hnonnegative)

private theorem integrable_bounded_mul_test
    {function test : CoordinateSpace dimension → ℝ} {bound : ℝ}
    (hfunction : Measurable function) (hbound : ∀ point, |function point| ≤ bound)
    (htest : Continuous test) (hsupport : HasCompactSupport test) :
    Integrable (fun point => function point * test point) volume := by
  have hlocal := locallyIntegrable_of_ae_bound hfunction (Eventually.of_forall hbound)
  simpa only [smul_eq_mul] using
    hlocal.integrable_smul_right_of_hasCompactSupport htest hsupport

/-- Splitting and reflecting the integral needs integrability of the
coefficient times the test function. A globally bounded coefficient has it. -/
theorem integral_signedExtension_mul_of_bounded
    (normal : Fin dimension) (sign : ℝ)
    {function test : CoordinateSpace dimension → ℝ} {bound : ℝ}
    (hfunction : Measurable function) (hbound : ∀ point, |function point| ≤ bound)
    (htest : Continuous test) (hsupport : HasCompactSupport test) :
    (∫ point, signedExtension normal sign function point * test point) =
      ∫ point in upperHalfSpace normal,
        function point * (test point + sign * test (reflection normal point)) := by
  have htestReflection : Continuous (fun point => sign * test (reflection normal point)) :=
    continuous_const.mul (htest.comp (reflection normal).continuous)
  have hsupportReflection : HasCompactSupport
      (fun point => sign * test (reflection normal point)) :=
    (hsupport.comp_homeomorph (reflection normal).toHomeomorph).mul_left
  have hintegrable : Integrable
      (fun point => signedExtension normal sign function point * test point) volume :=
    integrable_bounded_mul_test (measurable_signedExtension normal sign hfunction)
      (signedExtension_abs_le normal sign hbound) htest hsupport
  have hsplit := integral_split_interface normal hintegrable.integrableOn hintegrable.integrableOn
  have hupper :
      (∫ point in upperHalfSpace normal, signedExtension normal sign function point * test point) =
        ∫ point in upperHalfSpace normal, function point * test point :=
    setIntegral_congr_fun (measurableSet_upperHalfSpace normal) fun point hpoint => by
      rw [signedExtension_of_nonneg normal sign function hpoint.le]
  have hlower :
      (∫ point in upperHalfSpace normal,
        signedExtension normal sign function (reflection normal point) *
          test (reflection normal point)) =
        ∫ point in upperHalfSpace normal,
          function point * (sign * test (reflection normal point)) :=
    setIntegral_congr_fun (measurableSet_upperHalfSpace normal) fun point hpoint => by
      rw [signedExtension_reflection normal sign function hpoint]
      ring
  rw [hsplit, integral_lower_reflected, hupper, hlower, ← integral_add
    (integrable_bounded_mul_test hfunction hbound htest hsupport).integrableOn
    (integrable_bounded_mul_test hfunction hbound htestReflection hsupportReflection).integrableOn]
  exact setIntegral_congr_fun (measurableSet_upperHalfSpace normal) fun point _ => by ring

private theorem tendsto_normal_slabCut_one
    (normal : Fin dimension) {point : CoordinateSpace dimension}
    (hpoint : point ∈ upperHalfSpace normal) :
    Tendsto (fun n : ℕ => EllipticPdes.Extension.slabCut (EuclideanSpace.proj normal)
      ((n + 1 : ℝ)⁻¹) point) atTop (𝓝 1) := by
  change 0 < point normal at hpoint
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / point normal)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  refine (EllipticPdes.Extension.slabCut_eq_one (by positivity) ?_).symm
  have hmn : (2 : ℝ) / point normal < (n : ℝ) + 1 := by
    have hcast : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [div_lt_iff₀ hpoint] at hmn
  change 2 * (n + 1 : ℝ)⁻¹ ≤ point normal
  rw [inv_eq_one_div, mul_one_div, div_le_iff₀ (by positivity)]
  linarith

/-- The restriction of a bounded global weak derivative has no boundary
term when tested in a direction tangent to the flat interface. -/
theorem integral_upper_tangential_of_weakBddPair
    (normal direction : Fin dimension) (hdirection : direction ≠ normal)
    {function derivative : CoordinateSpace dimension → ℝ}
    (pair : WeakBddPair direction function derivative)
    {functionBound derivativeBound : ℝ}
    (hfunctionBound : ∀ point, |function point| ≤ functionBound)
    (hderivativeBound : ∀ point, |derivative point| ≤ derivativeBound)
    {test : CoordinateSpace dimension → ℝ}
    (htest : ContDiff ℝ (⊤ : ℕ∞) test) (hsupport : HasCompactSupport test) :
    (∫ point in upperHalfSpace normal, function point * partialD direction test point) =
      -(∫ point in upperHalfSpace normal, derivative point * test point) := by
  let cut (n : ℕ) : CoordinateSpace dimension → ℝ :=
    EllipticPdes.Extension.slabCut (EuclideanSpace.proj normal) ((n + 1 : ℝ)⁻¹)
  have hcut (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cut n) :=
    EllipticPdes.Extension.contDiff_slabCut _ _
  have hcutDerivative (n : ℕ) (point : CoordinateSpace dimension) :
      partialD direction (cut n) point = 0 := by
    change fderiv ℝ (cut n) point (EuclideanSpace.single direction 1) = 0
    rw [EllipticPdes.Extension.fderiv_slabCut]
    change deriv Real.smoothTransition _ *
      (EuclideanSpace.single direction (1 : ℝ) normal / ((n + 1 : ℝ)⁻¹)) = 0
    simp [Ne.symm hdirection]
  have hcutSupport (n : ℕ) : tsupport (fun point => cut n point * test point) ⊆ upperHalfSpace normal := by
    exact EllipticPdes.Extension.tsupport_mul_slabCut_subset (by positivity) test
  have hidentity (n : ℕ) :
      (∫ point in upperHalfSpace normal,
        (function point * partialD direction test point) * cut n point) =
        -(∫ point in upperHalfSpace normal, (derivative point * test point) * cut n point) := by
    have h := pair.hasWeakPartial (fun point => cut n point * test point)
      ((hcut n).mul htest) hsupport.mul_left
    have hproduct (point : CoordinateSpace dimension) :
        partialD direction (fun other => cut n other * test other) point =
          cut n point * partialD direction test point := by
      have hcalc := (((hcut n).differentiable (by simp) point).hasFDerivAt.mul
        (htest.differentiable (by simp) point).hasFDerivAt).fderiv
      change fderiv ℝ (cut n * test) point _ = _
      rw [hcalc]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      change cut n point * partialD direction test point +
        test point * partialD direction (cut n) point = _
      rw [hcutDerivative n point, mul_zero, add_zero]
    have hleftZero (point : CoordinateSpace dimension) (hpoint : point ∉ upperHalfSpace normal) :
        function point * partialD direction (fun other => cut n other * test other) point = 0 := by
      rw [image_eq_zero_of_notMem_tsupport
        (fun hm => hpoint (hcutSupport n (tsupport_partialD_subset direction _ hm))), mul_zero]
    have hrightZero (point : CoordinateSpace dimension) (hpoint : point ∉ upperHalfSpace normal) :
        derivative point * (cut n point * test point) = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (fun hm => hpoint (hcutSupport n hm)), mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hleftZero,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hrightZero] at h
    have hleft : (∫ point in upperHalfSpace normal,
        function point * partialD direction (fun other => cut n other * test other) point) =
        ∫ point in upperHalfSpace normal,
          (function point * partialD direction test point) * cut n point := by
      apply integral_congr_ae
      exact Eventually.of_forall fun point => by
        change function point * partialD direction (fun other => cut n other * test other) point =
          function point * partialD direction test point * cut n point
        rw [hproduct point]
        ring
    have hright : (∫ point in upperHalfSpace normal,
        derivative point * (cut n point * test point)) =
        ∫ point in upperHalfSpace normal, (derivative point * test point) * cut n point := by
      exact integral_congr_ae (Eventually.of_forall fun point => by ring)
    rwa [hleft, hright] at h
  have hfunctionIntegral : IntegrableOn
      (fun point => function point * partialD direction test point) (upperHalfSpace normal) volume :=
    (integrable_bounded_mul_test pair.measurable hfunctionBound
      (htest.continuous_partialD (by simp) direction) (hsupport.partialD direction)).integrableOn
  have hderivativeIntegral : IntegrableOn
      (fun point => derivative point * test point) (upperHalfSpace normal) volume :=
    (integrable_bounded_mul_test pair.measurable_deriv hderivativeBound
      htest.continuous hsupport).integrableOn
  have hcutBound (n : ℕ) (point : CoordinateSpace dimension) : ‖cut n point‖ ≤ (1 : ℝ) :=
    EllipticPdes.Extension.norm_slabCut_le_one _ _ _
  have hcutLimit (point : CoordinateSpace dimension) (hpoint : point ∈ upperHalfSpace normal) :
      Tendsto (fun n => cut n point) atTop (𝓝 (1 : ℝ)) :=
    tendsto_normal_slabCut_one normal hpoint
  have hleftLimit := EllipticPdes.Extension.tendsto_setIntegral_mul
    (measurableSet_upperHalfSpace normal) hfunctionIntegral
    (fun n => (hcut n).continuous) hcutBound hcutLimit
  have hrightLimit := EllipticPdes.Extension.tendsto_setIntegral_mul
    (measurableSet_upperHalfSpace normal) hderivativeIntegral
    (fun n => (hcut n).continuous) hcutBound hcutLimit
  simpa only [mul_one] using
    tendsto_nhds_unique (hleftLimit.congr hidentity) hrightLimit.neg

/-- Either sign is permitted. Only a tangential weak derivative is
asserted, so no interface trace condition is needed. -/
theorem weakBddPair_signedExtension_tangent
    (normal direction : Fin dimension) (hdirection : direction ≠ normal)
    (sign : ℝ) {function : CoordinateSpace dimension → ℝ}
    {constant : ℝ≥0} (hfunction : LipschitzWith constant function)
    {bound : ℝ} (hbound : ∀ point, |function point| ≤ bound) :
    WeakBddPair direction (signedExtension normal sign function)
      (signedExtension normal sign (partialD direction function)) := by
  have hpair := BoundaryH3.weakBddPair_of_lipschitz direction hfunction
    ⟨bound, Eventually.of_forall hbound⟩
  have hderivativeBound : ∀ point, |partialD direction function point| ≤ (constant : ℝ) :=
    BoundaryH3.partialD_abs_le_of_lipschitz direction hfunction
  refine ⟨measurable_signedExtension normal sign hpair.measurable,
    measurable_signedExtension normal sign hpair.measurable_deriv, ?_,
    ⟨max 1 |sign| * bound,
      Eventually.of_forall (signedExtension_abs_le normal sign hbound)⟩,
    ⟨max 1 |sign| * constant,
      Eventually.of_forall (signedExtension_abs_le normal sign hderivativeBound)⟩⟩
  intro test htest hsupport
  let foldedTest : CoordinateSpace dimension → ℝ :=
    fun point => test point + sign * test (reflection normal point)
  have hreflection : ContDiff ℝ (⊤ : ℕ∞) (fun point => test (reflection normal point)) :=
    htest.comp (reflection normal).toContinuousLinearEquiv.contDiff
  have hfolded : ContDiff ℝ (⊤ : ℕ∞) foldedTest := htest.add (contDiff_const.mul hreflection)
  have hfoldedSupport : HasCompactSupport foldedTest :=
    hsupport.add (hsupport.comp_homeomorph (reflection normal).toHomeomorph).mul_left
  have hfoldedDerivative (point : CoordinateSpace dimension) :
      partialD direction foldedTest point = partialD direction test point +
        sign * partialD direction test (reflection normal point) := by
    have hcalc := ((htest.differentiable (by simp) point).hasFDerivAt.add
      (((hreflection.differentiable (by simp) point).hasFDerivAt).const_mul sign)).fderiv
    change fderiv ℝ (test + fun other => sign * test (reflection normal other)) point
      (EuclideanSpace.single direction 1) = _
    rw [hcalc]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    change partialD direction test point +
      sign * partialD direction (fun other => test (reflection normal other)) point = _
    have hreflected : partialD direction (fun other => test (reflection normal other)) point =
        partialD direction test (reflection normal point) := by
      change partialDerivative direction (fun other => test (reflection normal other)) point =
        partialDerivative direction test (reflection normal point)
      rw [partialDerivative_comp_reflection (htest.differentiable (by simp))]
      simp only [reflectionSign, if_neg hdirection, one_mul]
    rw [hreflected]
  rw [integral_signedExtension_mul_of_bounded normal sign hpair.measurable hbound
    (htest.continuous_partialD (by simp) direction) (hsupport.partialD direction),
    integral_signedExtension_mul_of_bounded normal sign hpair.measurable_deriv
      hderivativeBound htest.continuous hsupport]
  have h := integral_upper_tangential_of_weakBddPair normal direction hdirection
    hpair hbound hderivativeBound hfolded hfoldedSupport
  simpa only [hfoldedDerivative, foldedTest] using h

/-- Classical differentiation of a signed reflection away from the
interface. Each normal differentiation contributes its reflection sign. -/
theorem partialD_signedExtension_of_ne
    (normal direction : Fin dimension) (sign : ℝ)
    (function : CoordinateSpace dimension → ℝ)
    {point : CoordinateSpace dimension} (hnonzero : point normal ≠ 0)
    (hfunction : ∀ other ∈ ({point, reflection normal point} : Set (CoordinateSpace dimension)),
      0 < other normal → DifferentiableAt ℝ function other) :
    partialD direction (signedExtension normal sign function) point =
      signedExtension normal (sign * reflectionSign normal direction)
        (withinPartial normal direction function) point := by
  rcases lt_or_gt_of_ne hnonzero with hnegative | hpositive
  · have hreflected : 0 < reflection normal point normal := by
      rw [reflection_apply_normal]
      linarith
    have hderivative := ((hfunction _ (by simp) hreflected).hasFDerivAt.comp point
      (reflection normal).toContinuousLinearEquiv.hasFDerivAt).const_mul sign
    have hformula : signedExtension normal sign function =ᶠ[𝓝 point]
        fun other => sign * function (reflection normal other) := by
      filter_upwards [(isOpen_lt (EuclideanSpace.proj normal).continuous continuous_const).mem_nhds
        hnegative] with other hother
      exact signedExtension_of_neg normal sign function hother
    have hdirection : reflection normal (EuclideanSpace.single direction 1) =
        reflectionSign normal direction • EuclideanSpace.single direction 1 := by
      ext index
      by_cases hindex : index = direction
      · subst index
        simp
      · simp [hindex]
    rw [partialD, hformula.fderiv_eq]
    change fderiv ℝ (fun other => sign * (function ∘ reflection normal) other) point
      (EuclideanSpace.single direction 1) = _
    rw [hderivative.fderiv]
    change sign * fderiv ℝ function (reflection normal point)
      (reflection normal (EuclideanSpace.single direction 1)) = _
    rw [hdirection, map_smul, smul_eq_mul,
      signedExtension_of_neg normal _ _ hnegative,
      withinPartial_eq_partialDerivative normal direction function hreflected]
    change sign * (reflectionSign normal direction * partialD direction function
      (reflection normal point)) = _
    change sign * (reflectionSign normal direction * partialD direction function
      (reflection normal point)) =
        sign * reflectionSign normal direction * partialD direction function (reflection normal point)
    ring
  · have hformula : signedExtension normal sign function =ᶠ[𝓝 point] function := by
      filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous).mem_nhds
        hpositive] with other hother
      exact signedExtension_of_nonneg normal sign function hother.le
    rw [partialD, hformula.fderiv_eq,
      signedExtension_of_nonneg normal _ _ hpositive.le,
      withinPartial_eq_partialDerivative normal direction function hpositive]
    rfl

end JSPPenrose.NeumannReflection
