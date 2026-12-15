module

public import JSPPenrose.ReflectedCoefficientExtension
public import EllipticPdes.Regularity.CoeffLipWeakGrad
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Tangential derivatives of normally adapted reflected coefficients admit
bounded Lipschitz extensions from a smaller ball. The original coefficient
is differentiated within the closed upper half-space. Its zero face trace
has zero tangential derivative, which preserves the mixed-entry parity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff NNReal

namespace JSPPenrose.NeumannReflection

variable {dimension : ℕ}

def closedUpperHalfSpace (normal : Fin dimension) : Set (CoordinateSpace dimension) :=
  {point | 0 ≤ point normal}

def withinPartial (normal index : Fin dimension) (function : CoordinateSpace dimension → ℝ)
    (point : CoordinateSpace dimension) : ℝ :=
  fderivWithin ℝ function (closedUpperHalfSpace normal) point (EuclideanSpace.single index 1)

theorem closedUpperHalfSpace_mem_nhds (normal : Fin dimension) {point : CoordinateSpace dimension}
    (hpoint : 0 < point normal) : closedUpperHalfSpace normal ∈ 𝓝 point := by
  apply mem_of_superset
    ((isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous).mem_nhds hpoint)
  exact fun _ hother => hother.le

theorem uniqueDiffOn_closedUpperHalfSpace (normal : Fin dimension) :
    UniqueDiffOn ℝ (closedUpperHalfSpace normal) := by
  apply uniqueDiffOn_convex
    ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj normal).toLinearMap)
  refine ⟨EuclideanSpace.single normal 1, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact closedUpperHalfSpace_mem_nhds normal (by simp)

theorem withinPartial_eq_partialDerivative (normal index : Fin dimension)
    (function : CoordinateSpace dimension → ℝ) {point : CoordinateSpace dimension}
    (hpositive : 0 < point normal) :
    withinPartial normal index function point = partialDerivative index function point := by
  rw [withinPartial, fderivWithin_of_mem_nhds (closedUpperHalfSpace_mem_nhds normal hpositive)]
  rfl

set_option maxHeartbeats 800000 in
theorem withinPartial_tangent_zero_of_trace
    (normal tangent : Fin dimension) (htangent : tangent ≠ normal)
    (base : CoordinateSpace dimension) (radius : ℝ)
    {function : CoordinateSpace dimension → ℝ} {point : CoordinateSpace dimension}
    (hpoint : point ∈ Metric.ball base radius) (hzero : point normal = 0)
    (hfunction : DifferentiableWithinAt ℝ function (closedUpperHalfSpace normal) point)
    (htrace : ∀ other ∈ Metric.ball base radius, other normal = 0 → function other = 0) :
    withinPartial normal tangent function point = 0 := by
  let line : ℝ → CoordinateSpace dimension :=
    fun parameter => point + parameter • EuclideanSpace.single tangent 1
  have hline : HasDerivAt line (EuclideanSpace.single tangent 1) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single tangent (1 : ℝ))).const_add point using 1 <;>
      simp only [line, id_eq, one_smul]
  have hlineZero : line 0 = point := by simp [line]
  have hheight (parameter : ℝ) : line parameter normal = 0 := by
    simp [line, hzero, Ne.symm htangent]
  have hlineUpper : ∀ᶠ parameter in 𝓝 (0 : ℝ), line parameter ∈ closedUpperHalfSpace normal :=
    Eventually.of_forall fun parameter => by simp only [closedUpperHalfSpace, hheight, le_refl, mem_ofPred_eq]
  have hcomposition : HasDerivAt (function ∘ line)
      (withinPartial normal tangent function point) 0 := by
    simpa only [withinPartial] using hfunction.hasFDerivWithinAt.comp_hasDerivAt_of_eq
      0 hline hlineUpper hlineZero.symm
  have hlineBall : ∀ᶠ parameter in 𝓝 (0 : ℝ), line parameter ∈ Metric.ball base radius := by
    have hball : Metric.ball base radius ∈ 𝓝 (line 0) := by
      rw [hlineZero]
      exact Metric.isOpen_ball.mem_nhds hpoint
    exact hline.continuousAt.eventually hball
  have hcompositionZero : function ∘ line =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [hlineBall] with parameter hparameter
    exact htrace (line parameter) hparameter (hheight parameter)
  exact hcomposition.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hcompositionZero)

theorem withinPartial_contDiffOn_halfBall
    (normal index : Fin dimension) (base : CoordinateSpace dimension) (radius : ℝ)
    {function : CoordinateSpace dimension → ℝ}
    (hfunction : ∀ point ∈ Metric.closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 function (closedUpperHalfSpace normal) point) :
    ContDiffOn ℝ 1 (withinPartial normal index function)
      (Metric.closedBall base radius ∩ closedUpperHalfSpace normal) := by
  intro point hpoint
  exact (((hfunction point hpoint).fderivWithin_right
    (uniqueDiffOn_closedUpperHalfSpace normal) (by norm_num) hpoint.2).clm_apply
      contDiffWithinAt_const).mono inter_subset_right

theorem signedExtension_lipschitzWith (normal : Fin dimension) (sign : ℝ)
    (hsign : sign = 1 ∨ sign = -1) {function : CoordinateSpace dimension → ℝ}
    {constant : ℝ≥0}
    (hfunction : LipschitzWith constant function)
    (htrace : sign = -1 → ∀ point, point normal = 0 → function point = 0) :
    LipschitzWith constant (signedExtension normal sign function) := by
  have hbound (first second : CoordinateSpace dimension) :
      |function first - function second| ≤ constant * ‖first - second‖ := by
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hfunction.dist_le_mul first second
  rcases hsign with rfl | rfl
  · exact evenExtension_lipschitzWith normal (fun first _ second _ => hbound first second)
  · apply LipschitzWith.of_dist_le_mul
    intro first second
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
      oddExtension_lipschitz normal function constant constant.coe_nonneg
        (fun first _ second _ => hbound first second) (htrace rfl) first second

theorem exists_bounded_lipschitz_signed_withinPartial
    (normal tangent : Fin dimension) (htangent : tangent ≠ normal)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (radius outerRadius : ℝ) (hradius : 0 ≤ radius) (houter : radius < outerRadius)
    (sign : ℝ) (hsign : sign = 1 ∨ sign = -1)
    (function : CoordinateSpace dimension → ℝ)
    (hfunction : ∀ point ∈ Metric.closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 function (closedUpperHalfSpace normal) point)
    (htrace : sign = -1 → ∀ point ∈ Metric.ball base outerRadius,
      point normal = 0 → function point = 0) :
    ∃ extension : CoordinateSpace dimension → ℝ, ∃ constant : ℝ≥0, ∃ bound : ℝ,
      LipschitzWith constant extension ∧ (∀ point, |extension point| ≤ bound) ∧
      ∀ point ∈ Metric.closedBall base radius,
        extension point = signedExtension normal sign (withinPartial normal tangent function) point := by
  let region := Metric.closedBall base radius ∩ closedUpperHalfSpace normal
  let derivative := withinPartial normal tangent function
  let projection := upperHalfBallProjection normal base radius hradius
  let upperExtension := derivative ∘ projection
  let extension := signedExtension normal sign upperExtension
  have hcompact : IsCompact region := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have hconvex : Convex ℝ region := (convex_closedBall base radius).inter
    ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj normal).toLinearMap)
  have hderivative : ContDiffOn ℝ 1 derivative region :=
    withinPartial_contDiffOn_halfBall normal tangent base radius hfunction
  obtain ⟨constant, hconstant⟩ := hderivative.exists_lipschitzOnWith one_ne_zero hconvex hcompact
  have hprojection (point : CoordinateSpace dimension) : projection point ∈ region :=
    upperHalfBallProjection_mem normal base hbase radius hradius point
  have hupperExtension : LipschitzWith constant upperExtension := by
    have h := hconstant.comp
      ((upperHalfBallProjection_lipschitzWith normal base radius hradius).lipschitzOnWith (s := univ))
      (fun point _ => hprojection point)
    simpa only [upperExtension, projection, mul_one] using lipschitzOnWith_univ.mp h
  have hderivativeZero (point : CoordinateSpace dimension) (hpoint : point ∈ region)
      (hzero : point normal = 0) (hsign : sign = -1) : derivative point = 0 := by
    apply withinPartial_tangent_zero_of_trace normal tangent htangent base outerRadius
      (Metric.closedBall_subset_ball houter hpoint.1) hzero
      ((hfunction point hpoint).differentiableWithinAt (by norm_num))
    exact htrace hsign
  have hupperTrace (hsign : sign = -1) (point : CoordinateSpace dimension)
      (hzero : point normal = 0) : upperExtension point = 0 := by
    exact hderivativeZero (projection point) (hprojection point)
      (upperHalfBallProjection_normal_zero normal base hbase radius hradius hzero) hsign
  have hextension : LipschitzWith constant extension :=
    signedExtension_lipschitzWith normal sign hsign hupperExtension hupperTrace
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hderivative.continuousOn
  have hsignAbs : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
  refine ⟨extension, constant, bound, hextension, ?_, ?_⟩
  · intro point
    by_cases hpoint : 0 ≤ point normal
    · simpa only [extension, signedExtension_of_nonneg normal sign upperExtension hpoint,
        upperExtension, Function.comp_apply, Real.norm_eq_abs] using hbound _ (hprojection point)
    · have hnegative : point normal < 0 := lt_of_not_ge hpoint
      simpa only [extension, signedExtension_of_neg normal sign upperExtension hnegative,
        abs_mul, hsignAbs, one_mul, upperExtension, Function.comp_apply, Real.norm_eq_abs] using
        hbound _ (hprojection (reflection normal point))
  · intro point hpoint
    change extension point = signedExtension normal sign derivative point
    have hfix (other : CoordinateSpace dimension)
        (hother : other ∈ Metric.closedBall base radius) (hnonnegative : 0 ≤ other normal) :
        upperExtension other = derivative other := by
      change derivative (projection other) = derivative other
      rw [show projection other = other from
        upperHalfBallProjection_eq_self normal base radius hradius ⟨hother, hnonnegative⟩]
    by_cases hnonnegative : 0 ≤ point normal
    · simp only [extension, signedExtension_of_nonneg normal sign upperExtension hnonnegative,
        signedExtension_of_nonneg normal sign derivative hnonnegative, hfix point hpoint hnonnegative]
    · have hnegative : point normal < 0 := lt_of_not_ge hnonnegative
      have hreflected : reflection normal point ∈ Metric.closedBall base radius := by
        simpa only [Metric.mem_closedBall, reflection_dist_center normal base hbase] using hpoint
      have hpositive : 0 ≤ reflection normal point normal := by
        rw [reflection_apply_normal]
        linarith
      simp only [extension, signedExtension_of_neg normal sign upperExtension hnegative,
        signedExtension_of_neg normal sign derivative hnegative,
        hfix _ hreflected hpositive]

theorem partialDerivative_signedExtension_tangent
    (normal tangent : Fin dimension) (htangent : tangent ≠ normal)
    (sign : ℝ) (function : CoordinateSpace dimension → ℝ)
    {point : CoordinateSpace dimension} (hnonzero : point normal ≠ 0)
    (hfunction : ∀ other ∈ ({point, reflection normal point} : Set (CoordinateSpace dimension)),
      0 < other normal → DifferentiableAt ℝ function other) :
    partialDerivative tangent (signedExtension normal sign function) point =
      signedExtension normal sign (withinPartial normal tangent function) point := by
  rcases lt_or_gt_of_ne hnonzero with hnegative | hpositive
  · have hreflected : 0 < reflection normal point normal := by
      rw [reflection_apply_normal]
      linarith
    have hderivative := ((hfunction _ (by simp) hreflected).hasFDerivAt.comp point
      (reflection normal).toContinuousLinearEquiv.hasFDerivAt).const_mul sign
    change HasFDerivAt (fun other => sign * function (reflection normal other))
      (sign • ((fderiv ℝ function (reflection normal point)).comp
        (reflection normal).toContinuousLinearEquiv.toContinuousLinearMap)) point at hderivative
    have hformula : signedExtension normal sign function =ᶠ[𝓝 point]
        fun other => sign * function (reflection normal other) := by
      filter_upwards [(isOpen_lt (EuclideanSpace.proj normal).continuous continuous_const).mem_nhds
        hnegative] with other hother
      exact signedExtension_of_neg normal sign function hother
    have hdirection : reflection normal (EuclideanSpace.single tangent 1) =
        EuclideanSpace.single tangent 1 := by
      ext index
      by_cases hindex : index = tangent
      · subst index
        simp [reflectionSign, htangent]
      · simp [hindex]
    rw [partialDerivative, hformula.fderiv_eq, hderivative.fderiv]
    change sign * fderiv ℝ function (reflection normal point)
      (reflection normal (EuclideanSpace.single tangent 1)) = _
    rw [hdirection, signedExtension_of_neg normal sign _ hnegative,
      withinPartial_eq_partialDerivative normal tangent function hreflected]
    rfl
  · have hformula : signedExtension normal sign function =ᶠ[𝓝 point] function := by
      filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous).mem_nhds
        hpositive] with other hother
      exact signedExtension_of_nonneg normal sign function hother.le
    rw [partialDerivative, hformula.fderiv_eq,
      signedExtension_of_nonneg normal sign _ hpositive.le,
      withinPartial_eq_partialDerivative normal tangent function hpositive]
    rfl

theorem reflectionSign_product_cases (normal row column : Fin dimension) :
    reflectionSign normal row * reflectionSign normal column = 1 ∨
      reflectionSign normal row * reflectionSign normal column = -1 := by
  by_cases hrow : row = normal <;> by_cases hcolumn : column = normal <;>
    simp [reflectionSign, hrow, hcolumn]

theorem reflectionSign_product_ne_one (normal row column : Fin dimension)
    (hnegative : reflectionSign normal row * reflectionSign normal column = -1) :
    ¬(row = normal ↔ column = normal) := by
  intro hequivalent
  by_cases hrow : row = normal
  · have hcolumn := hequivalent.mp hrow
    subst row
    subst column
    norm_num [reflectionSign] at hnegative
  · have hcolumn : column ≠ normal := fun hcolumn => hrow (hequivalent.mpr hcolumn)
    norm_num [reflectionSign, hrow, hcolumn] at hnegative

/-- The tangential derivative is extended independently. Its global derivatives
are used only through their agreement with the reflected coefficient inside the ball. -/
theorem exists_bounded_lipschitz_reflected_tangent
    (normal tangent : Fin dimension) (htangent : tangent ≠ normal)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (radius outerRadius : ℝ) (hradius : 0 ≤ radius) (houter : radius < outerRadius)
    (matrix : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ)
    (hregular : ∀ row column, ∀ point ∈ Metric.closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 (fun other => matrix other row column) (closedUpperHalfSpace normal) point)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point ∈ Metric.ball base outerRadius, point normal = 0 → matrix point row column = 0) :
    ∃ derivative : Fin dimension → Fin dimension → CoordinateSpace dimension → ℝ,
      ∃ constant : ℝ≥0, ∃ bound : ℝ,
        (∀ row column, LipschitzWith constant (derivative row column)) ∧
        (∀ point row column, |derivative row column point| ≤ bound) ∧
        ∀ row column, ∀ point ∈ Metric.closedBall base radius,
          derivative row column point =
            signedExtension normal (reflectionSign normal row * reflectionSign normal column)
              (withinPartial normal tangent (fun other => matrix other row column)) point := by
  have hexists (pair : Fin dimension × Fin dimension) :=
    exists_bounded_lipschitz_signed_withinPartial normal tangent htangent base hbase
      radius outerRadius hradius houter (reflectionSign normal pair.1 * reflectionSign normal pair.2)
      (reflectionSign_product_cases normal pair.1 pair.2) (fun point => matrix point pair.1 pair.2)
      (hregular pair.1 pair.2)
      (fun hnegative => hmixed pair.1 pair.2 (reflectionSign_product_ne_one normal pair.1 pair.2 hnegative))
  choose derivative constant bound hregularDerivative hbounded hagree using hexists
  refine ⟨fun row column => derivative (row, column), ∑ pair, constant pair,
    ∑ pair, |bound pair|, ?_, ?_, ?_⟩
  · intro row column
    apply (hregularDerivative (row, column)).weaken
    exact Finset.single_le_sum (fun pair _ => bot_le) (Finset.mem_univ (row, column))
  · intro point row column
    exact (hbounded (row, column) point).trans
      ((le_abs_self _).trans (Finset.single_le_sum (fun pair _ => abs_nonneg (bound pair))
        (Finset.mem_univ (row, column))))
  · intro row column point hpoint
    exact hagree (row, column) point hpoint

theorem coeffDa_reflected_tangent_ae_eq
    (normal tangent : Fin dimension) (htangent : tangent ≠ normal)
    (base : CoordinateSpace dimension) (hbase : base normal = 0) (radius : ℝ)
    (matrix : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ)
    (hregular : ∀ row column, ∀ point ∈ Metric.closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 (fun other => matrix other row column) (closedUpperHalfSpace normal) point)
    (operator : EllipticPdes.Sobolev.EllipticCoeff dimension)
    (hoperator : ∀ point ∈ Metric.ball base radius,
      operator.a point = reflectedMatrix normal matrix point)
    (derivative : Fin dimension → Fin dimension → CoordinateSpace dimension → ℝ)
    (hderivative : ∀ row column, ∀ point ∈ Metric.closedBall base radius,
      derivative row column point =
        signedExtension normal (reflectionSign normal row * reflectionSign normal column)
          (withinPartial normal tangent (fun other => matrix other row column)) point)
    (row column : Fin dimension) :
    EllipticPdes.Regularity.coeffDa operator tangent row column =ᵐ[volume.restrict (Metric.ball base radius)]
      derivative row column := by
  have hnonzero : ∀ᵐ point : CoordinateSpace dimension ∂volume, point normal ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using volume_interface normal
  filter_upwards [ae_restrict_of_ae hnonzero,
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with point hnonzero hpoint
  have hlocal : (fun other => operator.a other row column) =ᶠ[𝓝 point]
      (fun other => reflectedMatrix normal matrix other row column) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hpoint] with other hother
    exact congrFun (congrFun (hoperator other hother) row) column
  have hfunction (other : CoordinateSpace dimension)
      (hother : other ∈ ({point, reflection normal point} : Set (CoordinateSpace dimension)))
      (hpositive : 0 < other normal) : DifferentiableAt ℝ (fun x => matrix x row column) other := by
    have hball : other ∈ Metric.closedBall base radius := by
      rcases Set.mem_insert_iff.mp hother with rfl | hother
      · exact Metric.ball_subset_closedBall hpoint
      · have hequal : other = reflection normal point := Set.mem_singleton_iff.mp hother
        rw [hequal]
        simpa only [Metric.mem_closedBall, reflection_dist_center normal base hbase] using
          Metric.ball_subset_closedBall hpoint
    exact ((hregular row column other ⟨hball, hpositive.le⟩).differentiableWithinAt
      (by norm_num)).differentiableAt (closedUpperHalfSpace_mem_nhds normal hpositive)
  change fderiv ℝ (fun other => operator.a other row column) point
    (EuclideanSpace.single tangent 1) = derivative row column point
  rw [hlocal.fderiv_eq, hderivative row column point (Metric.ball_subset_closedBall hpoint)]
  exact partialDerivative_signedExtension_tangent normal tangent htangent
    (reflectionSign normal row * reflectionSign normal column)
    (fun other => matrix other row column) hnonzero hfunction

end JSPPenrose.NeumannReflection
