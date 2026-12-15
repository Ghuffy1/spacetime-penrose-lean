module

public import JSPPenrose.ActualSecondTangentialEquation
public import JSPPenrose.SecondTangentialGradientMatch
public import JSPPenrose.SourceH2Iterated
public import JSPPenrose.BoundarySemilinearBootstrap

/-!
Assembly on nested balls. A reflected H1 weak solution first yields H2.
One tangential differentiation then yields the mixed third derivatives
needed to form the second tangential equation. The scalar source is H2
only on the upper half-ball. Its first and second tangential derivatives
are reflected separately.

The inner upper-side H3 family is used to identify the gradient of the
new second equation. All full-ball third derivatives are obtained from
the Lipschitz H2 estimate applied to the first differentiated equation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology ContDiff NNReal ENNReal

namespace JSPPenrose.BoundaryH4

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection JSPPenrose.WeakRegularizedSource JSPPenrose.BoundaryH3

private theorem reflected_weak_gradient_of_C1Within
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (function : SpatialPoint → ℝ)
    (hfunction : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 function (closedUpperHalfSpace normal) point) :
    HasWeakGradOn (ball base radius) (evenExtension normal function)
      (gradientExtension normal (fun index => withinPartial normal index function)) := by
  have hfunctionOn : ContDiffOn ℝ 1 function
      (closedBall base radius ∩ {point | 0 ≤ point normal}) :=
    fun point hp => (hfunction point hp).mono inter_subset_right
  have hweak := hasWeakGradOn_evenExtension_halfBall normal radius base hbase hfunctionOn
  apply hweak.congr_ae Filter.EventuallyEq.rfl
  intro index
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point normal ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using volume_interface normal
  filter_upwards [ae_restrict_of_ae hnonzero] with point hnonzero
  rcases lt_or_gt_of_ne hnonzero with hnegative | hpositive
  · have hreflected : 0 < reflection normal point normal := by
      rw [reflection_apply_normal]
      linarith
    simp only [gradientExtension, signedExtension_of_neg normal _ _ hnegative,
      withinPartial_eq_partialDerivative normal index function hreflected]
    rfl
  · simp only [gradientExtension, signedExtension_of_nonneg normal _ _ hpositive.le,
      withinPartial_eq_partialDerivative normal index function hpositive]
    rfl

private theorem scalarH2Data_weakGradients
    (region : Set SpatialPoint) (hregion : IsOpen region)
    [IsFiniteMeasure (volume.restrict region)]
    (source : SpatialPoint → ℝ) (data : ScalarH2Data region hregion source) :
    MemLp source 2 (volume.restrict region) ∧
      (∀ index, MemLp (data.derivative index) 2 (volume.restrict region)) ∧
      HasWeakGradOn region source data.derivative ∧
      (∀ first second, MemLp
        (fun point => data.secondDerivative first point (spatialDirection second)) 2
        (volume.restrict region)) ∧
      ∀ first, HasWeakGradOn region (data.derivative first)
        (fun second point => data.secondDerivative first point (spatialDirection second)) := by
  have hsource : MemLp source 2 (volume.restrict region) := data.value_top.mono_exponent (by simp)
  have hfirst (index : SpatialIndex) : MemLp (data.derivative index) 2 (volume.restrict region) :=
    (data.derivative_six index).mono_exponent (by norm_num)
  have hsecond (first second : SpatialIndex) : MemLp
      (fun point => data.secondDerivative first point (spatialDirection second)) 2
      (volume.restrict region) :=
    memLp_eval_clm (E := SpatialPoint) (μ := volume) (Ω := (⟨region, hregion⟩ : Opens SpatialPoint))
      (G := data.secondDerivative first) (p := (2 : ℝ≥0∞)) (data.second_two first)
      (spatialDirection second)
  refine ⟨hsource, hfirst, ?_, hsecond, ?_⟩
  · exact (hasWeakGradOn_iff_hasWeakFDerivOn hregion
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hsource.integrable (by norm_num)).locallyIntegrable)
      (fun index => locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hfirst index).integrable (by norm_num)).locallyIntegrable)).mpr data.weak_derivative
  · intro first test htest hsupport hsubset second
    have hweak := data.weak_second first (spatialDirection second)
    have halong := (hasWeakDerivAlong_iff_hasWeakLineDerivOn hregion
      hweak.locallyIntegrableOn_fun hweak.locallyIntegrableOn).mpr hweak
    exact halong test htest hsupport hsubset

/-- Only tangential source derivatives are extended twice. -/
private theorem exists_source_tangential_classes
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (source : SpatialPoint → ℝ)
    (data : ScalarH2Data (openUpperHalfBall normal base outerRadius)
      (isOpen_openUpperHalfBall normal base outerRadius) source) :
    ∃ sourceClass : L2D (ball base radius),
      ∃ firstClass : SpatialIndex → L2D (ball base radius),
        ∃ secondClass : SpatialIndex → SpatialIndex → L2D (ball base radius),
          sourceClass =ᵐ[volume.restrict (ball base radius)] evenExtension normal source ∧
          (∀ first, firstClass first =ᵐ[volume.restrict (ball base radius)]
            evenExtension normal (data.derivative first)) ∧
          (∀ first, first ≠ normal →
            HasWeakDerivOn (ball base radius) first sourceClass (firstClass first)) ∧
          ∀ first second, first ≠ normal → second ≠ normal →
            HasWeakDerivOn (ball base radius) second (firstClass first) (secondClass first second) := by
  let upper := openUpperHalfBall normal base outerRadius
  let : IsFiniteMeasure (volume.restrict upper) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show upper ⊆ closedBall base outerRadius from
      inter_subset_left.trans ball_subset_closedBall)).trans_lt
        (isCompact_closedBall base outerRadius).measure_lt_top⟩
  obtain ⟨hsource, hfirst, hsourceWeak, hsecond, hfirstWeak⟩ :=
    scalarH2Data_weakGradients upper (isOpen_openUpperHalfBall normal base outerRadius) source data
  have hsubset : openUpperHalfBall normal base radius ⊆ upper :=
    inter_subset_inter_left _ (ball_subset_ball hradii.le)
  have hsourceReflected := memLp_signedExtension_on_ball normal 1 radius base hbase
    (hsource.mono_measure (Measure.restrict_mono hsubset le_rfl))
  have hfirstReflected (first : SpatialIndex) :=
    memLp_signedExtension_on_ball normal 1 radius base hbase
      ((hfirst first).mono_measure (Measure.restrict_mono hsubset le_rfl))
  have hsecondReflected (first second : SpatialIndex) :=
    memLp_signedExtension_on_ball normal 1 radius base hbase
      ((hsecond first second).mono_measure (Measure.restrict_mono hsubset le_rfl))
  let sourceClass := hsourceReflected.toLp (evenExtension normal source)
  let firstClass (first : SpatialIndex) :=
    (hfirstReflected first).toLp (evenExtension normal (data.derivative first))
  let secondClass (first second : SpatialIndex) :=
    (hsecondReflected first second).toLp
      (evenExtension normal (fun point => data.secondDerivative first point (spatialDirection second)))
  have hfirstDerivative (first : SpatialIndex) (hfirstTangent : first ≠ normal) :
      HasWeakDerivOn (ball base radius) first sourceClass (firstClass first) := by
    obtain ⟨value, derivative, hvalue, hderivative, hweak⟩ :=
      exists_tangential_weak_derivative_of_evenExtension normal first hfirstTangent base hbase
        outerRadius radius hradius hradii source data.derivative hsource hfirst hsourceWeak
    have hvalueEq : value = sourceClass := Lp.ext (hvalue.trans hsourceReflected.coeFn_toLp.symm)
    have hderivativeEq : derivative = firstClass first :=
      Lp.ext (hderivative.trans (hfirstReflected first).coeFn_toLp.symm)
    simpa only [hvalueEq, hderivativeEq] using hweak
  refine ⟨sourceClass, firstClass, secondClass, hsourceReflected.coeFn_toLp,
    (fun first => (hfirstReflected first).coeFn_toLp), hfirstDerivative, ?_⟩
  intro first second hfirstTangent hsecondTangent
  obtain ⟨value, derivative, hvalue, hderivative, hweak⟩ :=
    exists_tangential_weak_derivative_of_evenExtension normal second hsecondTangent base hbase
      outerRadius radius hradius hradii (data.derivative first)
      (fun direction point => data.secondDerivative first point (spatialDirection direction))
      (hfirst first) (hsecond first) (hfirstWeak first)
  have hvalueEq : value = firstClass first :=
    Lp.ext (hvalue.trans (hfirstReflected first).coeFn_toLp.symm)
  have hderivativeEq : derivative = secondClass first second :=
    Lp.ext (hderivative.trans (hsecondReflected first second).coeFn_toLp.symm)
  simpa only [hvalueEq, hderivativeEq] using hweak

/-- A single tangential differentiated H2 estimate constructs both weak
interpretations of each mixed third derivative on a smaller ball. -/
private theorem exists_mixed_third_classes
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (normal tangent : SpatialIndex) (base : SpatialPoint)
    {radius outerRadius : ℝ} (hradii : radius < outerRadius)
    (coefficients : TwiceTangentialCoefficientData operator.toEllipticCoeff normal tangent base outerRadius)
    (function source sourceDerivative : L2D (ball base outerRadius))
    (gradient : SpatialIndex → L2D (ball base outerRadius))
    (hessian : SpatialIndex → SpatialIndex → L2D (ball base outerRadius))
    (hgradient : ∀ index, HasWeakDerivOn (ball base outerRadius) index function (gradient index))
    (hhessian : ∀ first second, HasWeakDerivOn (ball base outerRadius) first
      (gradient second) (hessian first second))
    (hsource : HasWeakDerivOn (ball base outerRadius) tangent source sourceDerivative)
    (hsolution : LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
      source function (fun index => gradient index)) :
    ∃ third : SpatialIndex → SpatialIndex → L2D (ball base radius),
      ∀ first last,
        HasWeakDerivAlong volume (EuclideanSpace.single last 1) (ball base radius)
          (hessian first tangent : SpatialPoint → ℝ) (third first last : SpatialPoint → ℝ) ∧
        HasWeakDerivAlong volume (EuclideanSpace.single tangent 1) (ball base radius)
          (hessian first last : SpatialPoint → ℝ) (third first last : SpatialPoint → ℝ) := by
  obtain ⟨_constant, _hnonnegative, hestimate⟩ :=
    exists_directional_third_weak_derivatives_on_compact operator hoperator htransport hzeroth
      isOpen_ball (isCompact_closedBall base radius) (closedBall_subset_ball hradii)
      coefficients.firstBound coefficients.firstDerivativeBound
  have hexists (first last : SpatialIndex) : ∃ derivative : L2D (closedBall base radius),
      HasWeakDerivOn (closedBall base radius) last
        (restrictL2 (Ω := closedBall base radius)
          (extendL2 isOpen_ball.measurableSet (hessian first tangent))) derivative := by
    obtain ⟨derivative, hderivative, _⟩ := hestimate tangent coefficients.first
      (fun row column => partialD column (coefficients.first row column))
      coefficients.first_eq (fun row column => coefficients.firstPair column row column)
      coefficients.first_bound (fun row column => coefficients.firstDerivative_bound column row column)
      function gradient hessian source sourceDerivative hgradient hhessian hsource hsolution first last
    exact ⟨derivative, hderivative⟩
  choose compactThird hcompactThird using hexists
  let third (first last : SpatialIndex) : L2D (ball base radius) :=
    restrictL2 (Ω := ball base radius) (extendL2 isClosed_closedBall.measurableSet (compactThird first last))
  have hthirdRep (first last : SpatialIndex) : (third first last : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] compactThird first last :=
    coeFn_restrictL2_extendL2_of_subset isClosed_closedBall.measurableSet isOpen_ball.measurableSet
      ball_subset_closedBall (compactThird first last)
  have hballSubset : ball base radius ⊆ ball base outerRadius := ball_subset_ball hradii.le
  have hhessianRep (first last : SpatialIndex) :
      (restrictL2 (Ω := closedBall base radius)
        (extendL2 isOpen_ball.measurableSet (hessian first last)) : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball base radius)] hessian first last :=
    ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isClosed_closedBall.measurableSet
        (closedBall_subset_ball hradii) (hessian first last))
  have hsymmetry := weak_hessian_symmetric_on_open isOpen_ball function gradient hessian hgradient hhessian
  refine ⟨third, ?_⟩
  intro first last
  have hlast : HasWeakDerivAlong volume (EuclideanSpace.single last 1) (ball base radius)
      (hessian first tangent : SpatialPoint → ℝ) (third first last : SpatialPoint → ℝ) := by
    have h := weakDerivativeOn_restrict_of_ae_eq ball_subset_closedBall last
      (hhessianRep first tangent) (hcompactThird first last)
    intro test htest hsupport hsubset
    have hright := integral_congr_ae ((hthirdRep first last).mono fun point hpoint =>
      congrArg (fun value : ℝ => value * test point) hpoint)
    rw [hright]
    exact h test htest hsupport hsubset
  have htangent : HasWeakDerivAlong volume (EuclideanSpace.single tangent 1) (ball base radius)
      (gradient first : SpatialPoint → ℝ) (hessian first tangent : SpatialPoint → ℝ) := by
    have h := weakDerivativeOn_restrict_of_ae_eq hballSubset tangent
      (Filter.EventuallyEq.rfl : (gradient first : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball base radius)] gradient first) (hhessian tangent first)
    simpa only [hsymmetry tangent first] using h
  have hlastGradient : HasWeakDerivAlong volume (EuclideanSpace.single last 1) (ball base radius)
      (gradient first : SpatialPoint → ℝ) (hessian first last : SpatialPoint → ℝ) := by
    have h := weakDerivativeOn_restrict_of_ae_eq hballSubset last
      (Filter.EventuallyEq.rfl : (gradient first : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball base radius)] gradient first) (hhessian last first)
    simpa only [hsymmetry last first] using h
  exact ⟨hlast, hasWeakDerivAlong_commute_of_second tangent last htangent hlastGradient hlast⟩

/-- From an actual reflected H1 solution and genuine upper-side H3,
construct all second tangential equations on a smaller full ball.
`upperThird direction row column` means D_direction D_row D_column u.
The source is only H2 on the upper half-ball. -/
theorem exists_second_equations_of_reflected_H1_and_upper_H3
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius middleRadius h2Radius outerRadius : ℝ}
    (hradius : 0 < radius) (hmiddle : radius < middleRadius)
    (hh2 : middleRadius < h2Radius) (houter : h2Radius < outerRadius)
    (matrix : TensorField)
    (hregular : ∀ row column, ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 3 (fun other => matrix other row column)
        (closedUpperHalfSpace normal) point)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point ∈ ball base outerRadius, point normal = 0 → matrix point row column = 0)
    (hop : ∀ point ∈ ball base h2Radius, operator.a point = reflectedMatrix normal matrix point)
    (sourceFunction : SpatialPoint → ℝ)
    (sourceData : ScalarH2Data (openUpperHalfBall normal base outerRadius)
      (isOpen_openUpperHalfBall normal base outerRadius) sourceFunction)
    (function source : L2D (ball base outerRadius))
    (gradient : SpatialIndex → L2D (ball base outerRadius))
    (hsourceRep : source =ᵐ[volume.restrict (ball base outerRadius)] evenExtension normal sourceFunction)
    (hgradient : ∀ index, HasWeakDerivOn (ball base outerRadius) index function (gradient index))
    (hsolution : LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
      source function (fun index => gradient index))
    (upperGradient : SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (upperHessian : SpatialIndex → SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (upperThird : SpatialIndex → SpatialIndex → SpatialIndex →
      L2D (openUpperHalfBall normal base radius))
    (hupperGradientRep : ∀ index, (gradient index : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] upperGradient index)
    (hupperHessian : ∀ first second, HasWeakDerivOn (openUpperHalfBall normal base radius)
      first (upperGradient second) (upperHessian first second))
    (hupperThird : ∀ direction first second, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction (upperHessian first second) (upperThird direction first second)) :
    ∀ first second, first ≠ normal → second ≠ normal →
      ∃ secondPartial : L2D (ball base middleRadius),
        ∃ secondGradient : SpatialIndex → L2D (ball base middleRadius),
          ∃ secondSource : L2D (ball base middleRadius),
            IsLocalWeakSolution operator (ball base middleRadius)
              (WithLp.toLp 2 (Fin.cons secondPartial secondGradient) : H1amb (ball base middleRadius))
              secondSource ∧
            ∀ direction, (secondGradient direction : SpatialPoint → ℝ)
              =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
                upperThird direction second first := by
  classical
  have hh2positive : 0 < h2Radius := (hradius.trans hmiddle).trans hh2
  have hmiddlepositive : 0 < middleRadius := hradius.trans hmiddle
  have h2Outer : ball base h2Radius ⊆ ball base outerRadius := ball_subset_ball houter.le
  have h2CompactOuter : closedBall base h2Radius ⊆ ball base outerRadius := closedBall_subset_ball houter
  have hmiddleH2 : ball base middleRadius ⊆ ball base h2Radius := ball_subset_ball hh2.le
  have hupperMiddle : openUpperHalfBall normal base radius ⊆ ball base middleRadius :=
    inter_subset_left.trans (ball_subset_ball hmiddle.le)
  have hupperH2 : openUpperHalfBall normal base radius ⊆ ball base h2Radius :=
    hupperMiddle.trans hmiddleH2
  have hupperOuter : openUpperHalfBall normal base radius ⊆ ball base outerRadius :=
    hupperH2.trans h2Outer
  let U : H1amb (ball base outerRadius) := WithLp.toLp 2 (Fin.cons function gradient)
  have hweakGradient : HasWeakGradOn (ball base outerRadius) function (fun index => gradient index) := by
    intro test htest hsupport hsubset index
    exact hgradient index test htest hsupport hsubset
  have hpackage := isLocalWeakSolution_of_localWeakSol operator (Lp.memLp function)
    (fun index => Lp.memLp (gradient index)) (Lp.memLp source) hweakGradient hsolution
  have hclass (value : L2D (ball base outerRadius)) : (Lp.memLp value).toLp value = value :=
    Lp.ext (Lp.memLp value).coeFn_toLp
  have hlocal : IsLocalWeakSolution operator (ball base outerRadius) U source := by
    simpa only [hclass] using hpackage
  obtain ⟨_h2Constant, _h2ConstantNonnegative, h2Estimate⟩ :=
    interior_H2_estimate_W12_of_isLipCoeff (n := 2) operator isOpen_ball hoperator
      (isCompact_closedBall base h2Radius) h2CompactOuter
  have h2Exists (first second : SpatialIndex) : ∃ value : L2D (closedBall base h2Radius),
      HasWeakDerivOn (closedBall base h2Radius) first
        (restrictL2 (Ω := closedBall base h2Radius)
          (extendL2 isOpen_ball.measurableSet (gradient second))) value := by
    obtain ⟨value, hvalue, _⟩ := h2Estimate U source hlocal first second
    refine ⟨value, ?_⟩
    have hcomponent : U second.succ = gradient second := rfl
    simpa only [hcomponent] using hvalue
  choose compactHessian hcompactHessian using h2Exists
  let restrictH2 : L2D (ball base outerRadius) → L2D (ball base h2Radius) :=
    fun value => restrictL2 (Ω := ball base h2Radius) (extendL2 isOpen_ball.measurableSet value)
  let hessianH2 (first second : SpatialIndex) : L2D (ball base h2Radius) :=
    restrictL2 (Ω := ball base h2Radius)
      (extendL2 isClosed_closedBall.measurableSet (compactHessian first second))
  have hhessianH2 (first second : SpatialIndex) : HasWeakDerivOn (ball base h2Radius) first
      (restrictH2 (gradient second)) (hessianH2 first second) := by
    have h := hasWeakDerivOn_restrictL2 isClosed_closedBall.measurableSet isOpen_ball.measurableSet
      ball_subset_closedBall first (hcompactHessian first second)
    change HasWeakDerivOn (ball base h2Radius) first
      (restrictL2 (Ω := ball base h2Radius) (extendL2 isClosed_closedBall.measurableSet
        (restrictL2 (Ω := closedBall base h2Radius)
          (extendL2 isOpen_ball.measurableSet (gradient second))))) (hessianH2 first second) at h
    rw [restrictL2_extendL2_trans isOpen_ball.measurableSet isClosed_closedBall.measurableSet
      isOpen_ball.measurableSet ball_subset_closedBall h2CompactOuter] at h
    exact h
  have hgradientH2 (index : SpatialIndex) : HasWeakDerivOn (ball base h2Radius) index
      (restrictH2 function) (restrictH2 (gradient index)) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet h2Outer index (hgradient index)
  have hsolutionH2 : LocalWeakSol (ball base h2Radius) operator.a operator.b operator.c
      (restrictH2 source) (restrictH2 function) (fun index => restrictH2 (gradient index)) :=
    localWeakSol_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet h2Outer
      operator function source gradient hsolution
  obtain ⟨sourceH2, sourceFirstH2, sourceSecondH2, hsourceH2Rep,
      _hsourceFirstH2Rep, hsourceFirstH2, hsourceSecondH2⟩ :=
    exists_source_tangential_classes normal base hbase hh2positive houter sourceFunction sourceData
  have hrestrictSource : (restrictH2 source : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base h2Radius)] evenExtension normal sourceFunction :=
    (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
      h2Outer source).trans (ae_restrict_of_ae_restrict_of_subset h2Outer hsourceRep)
  have hsourceH2Class : sourceH2 = restrictH2 source := Lp.ext (hsourceH2Rep.trans hrestrictSource.symm)
  have hsourceFirstActual (index : SpatialIndex) (hindex : index ≠ normal) :
      HasWeakDerivOn (ball base h2Radius) index (restrictH2 source) (sourceFirstH2 index) := by
    simpa only [hsourceH2Class] using hsourceFirstH2 index hindex
  have hcoefficients (direction : {index : SpatialIndex // index ≠ normal}) :
      Nonempty (TwiceTangentialCoefficientData operator.toEllipticCoeff
        normal direction.val base h2Radius) :=
    exists_twiceTangentialCoefficientData operator.toEllipticCoeff normal direction.val direction.property
      base hbase h2Radius outerRadius hh2positive.le houter matrix hregular hmixed hop
  let coefficients (direction : {index : SpatialIndex // index ≠ normal}) :=
    Classical.choice (hcoefficients direction)
  let restrictMiddle : L2D (ball base h2Radius) → L2D (ball base middleRadius) :=
    fun value => restrictL2 (Ω := ball base middleRadius) (extendL2 isOpen_ball.measurableSet value)
  let hessianMiddle (first second : SpatialIndex) := restrictMiddle (hessianH2 first second)
  have hgradientMiddle (index : SpatialIndex) : HasWeakDerivOn (ball base middleRadius) index
      (restrictMiddle (restrictH2 function)) (restrictMiddle (restrictH2 (gradient index))) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet hmiddleH2 index
      (hgradientH2 index)
  have hhessianMiddle (first second : SpatialIndex) : HasWeakDerivOn (ball base middleRadius) first
      (restrictMiddle (restrictH2 (gradient second))) (hessianMiddle first second) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet hmiddleH2 first
      (hhessianH2 first second)
  have hsolutionMiddle : LocalWeakSol (ball base middleRadius) operator.a operator.b operator.c
      (restrictMiddle (restrictH2 source)) (restrictMiddle (restrictH2 function))
      (fun index => restrictMiddle (restrictH2 (gradient index))) :=
    localWeakSol_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet hmiddleH2
      operator (restrictH2 function) (restrictH2 source) (fun index => restrictH2 (gradient index)) hsolutionH2
  have hgradientH2Rep (index : SpatialIndex) : (restrictH2 (gradient index) : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] upperGradient index := by
    have hrestricted : (restrictH2 (gradient index) : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] gradient index :=
      ae_restrict_of_ae_restrict_of_subset hupperH2
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
        h2Outer (gradient index))
    exact hrestricted.trans (hupperGradientRep index)
  have hhessianH2Rep (first second : SpatialIndex) : (hessianH2 first second : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] upperHessian first second :=
    derivative_class_eq_on_open_of_representations isOpen_ball.measurableSet
      (isOpen_openUpperHalfBall normal base radius) hupperH2 first (hgradientH2Rep second)
      (hhessianH2 first second) (hupperHessian first second)
  have hhessianMiddleRep (first second : SpatialIndex) : (hessianMiddle first second : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] upperHessian first second := by
    have hrestricted : (hessianMiddle first second : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] hessianH2 first second :=
      ae_restrict_of_ae_restrict_of_subset hupperMiddle
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
        hmiddleH2 (hessianH2 first second))
    exact hrestricted.trans (hhessianH2Rep first second)
  intro first second hfirstTangent hsecondTangent
  obtain ⟨firstThird, hfirstThird⟩ := exists_mixed_third_classes operator hoperator htransport hzeroth
    normal first base hh2 (coefficients ⟨first, hfirstTangent⟩)
    (restrictH2 function) (restrictH2 source) (sourceFirstH2 first)
    (fun index => restrictH2 (gradient index)) hessianH2 hgradientH2 hhessianH2
    (hsourceFirstActual first hfirstTangent) hsolutionH2
  obtain ⟨secondThird, hsecondThird⟩ := exists_mixed_third_classes operator hoperator htransport hzeroth
    normal second base hh2 (coefficients ⟨second, hsecondTangent⟩)
    (restrictH2 function) (restrictH2 source) (sourceFirstH2 second)
    (fun index => restrictH2 (gradient index)) hessianH2 hgradientH2 hhessianH2
    (hsourceFirstActual second hsecondTangent) hsolutionH2
  let firstHessian (row column : SpatialIndex) := firstThird column row
  let directionalThird (column row : SpatialIndex) := secondThird column row
  have hfirstHessian (row column : SpatialIndex) : HasWeakDerivOn (ball base middleRadius) row
      (hessianMiddle column first) (firstHessian row column) :=
    weakDerivOn_of_hasWeakDerivAlong (Subset.rfl : ball base middleRadius ⊆ ball base middleRadius) row
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
        hmiddleH2 (hessianH2 column first)) Filter.EventuallyEq.rfl (hfirstThird column row).1
  have hdirectionalThird (row column : SpatialIndex) : HasWeakDerivOn (ball base middleRadius) second
      (hessianMiddle column row) (directionalThird column row) :=
    weakDerivOn_of_hasWeakDerivAlong (Subset.rfl : ball base middleRadius ⊆ ball base middleRadius) second
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
        hmiddleH2 (hessianH2 column row)) Filter.EventuallyEq.rfl (hsecondThird column row).2
  have hsourceFirstMiddle : HasWeakDerivOn (ball base middleRadius) first
      (restrictMiddle (restrictH2 source)) (restrictMiddle (sourceFirstH2 first)) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet hmiddleH2 first
      (hsourceFirstActual first hfirstTangent)
  have hsourceSecondMiddle : HasWeakDerivOn (ball base middleRadius) second
      (restrictMiddle (sourceFirstH2 first)) (restrictMiddle (sourceSecondH2 first second)) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet isOpen_ball.measurableSet hmiddleH2 second
      (hsourceSecondH2 first second hfirstTangent hsecondTangent)
  have hregularMiddle (row column : SpatialIndex) (point : SpatialPoint)
      (hpoint : point ∈ closedBall base middleRadius ∩ closedUpperHalfSpace normal) :=
    hregular row column point ⟨closedBall_subset_closedBall hh2.le hpoint.1, hpoint.2⟩
  obtain ⟨secondSource, hsecondSolution⟩ :=
    exists_second_tangential_equation_of_oneSided_C3 operator hoperator htransport hzeroth
      normal first second hfirstTangent hsecondTangent base hbase middleRadius outerRadius
      hmiddlepositive.le (hh2.trans houter) matrix hregularMiddle hmixed
      (fun point hpoint => hop point (hmiddleH2 hpoint))
      (restrictMiddle (restrictH2 function)) (restrictMiddle (restrictH2 source))
      (restrictMiddle (sourceFirstH2 first)) (restrictMiddle (sourceSecondH2 first second))
      (fun index => restrictMiddle (restrictH2 (gradient index))) hessianMiddle directionalThird firstHessian
      hgradientMiddle hhessianMiddle hdirectionalThird hfirstHessian hsourceFirstMiddle
      hsourceSecondMiddle hsolutionMiddle
  refine ⟨hessianMiddle second first, (fun direction => firstHessian direction second),
    secondSource, hsecondSolution, ?_⟩
  exact second_tangential_gradient_agrees_with_upper_H3 normal base radius middleRadius hmiddle
    first second hessianMiddle firstHessian upperHessian upperThird hhessianMiddleRep hfirstHessian hupperThird

/-- Representation-level form for a genuine C1-within scalar. The
homogeneous reflected weak equation and its actual source are supplied
on the outer ball. The third fields are one-sided H3 representatives. -/
theorem exists_second_equations_of_C1Within_reflected_solution
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius middleRadius h2Radius outerRadius : ℝ}
    (hradius : 0 < radius) (hmiddle : radius < middleRadius)
    (hh2 : middleRadius < h2Radius) (houter : h2Radius < outerRadius)
    (matrix : TensorField)
    (hregular : ∀ row column, ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 3 (fun other => matrix other row column)
        (closedUpperHalfSpace normal) point)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point ∈ ball base outerRadius, point normal = 0 → matrix point row column = 0)
    (hop : ∀ point ∈ ball base h2Radius, operator.a point = reflectedMatrix normal matrix point)
    (function source : SpatialPoint → ℝ)
    (hfunction : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 function (closedUpperHalfSpace normal) point)
    (sourceData : ScalarH2Data (openUpperHalfBall normal base outerRadius)
      (isOpen_openUpperHalfBall normal base outerRadius) source)
    (hessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (thirdField : SpatialIndex → SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hhessian : ∀ first, HasWeakGradOn (openUpperHalfBall normal base radius)
      (withinPartial normal first function) (hessian first))
    (hthird : ∀ first second, HasWeakGradOn (openUpperHalfBall normal base radius)
      (hessian first second) (thirdField first second))
    (hhessianL2 : ∀ first second, MemLp (hessian first second) 2
      (volume.restrict (openUpperHalfBall normal base radius)))
    (hthirdL2 : ∀ first second direction, MemLp (thirdField first second direction) 2
      (volume.restrict (openUpperHalfBall normal base radius)))
    (hsolution : LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
      (evenExtension normal source) (evenExtension normal function)
      (gradientExtension normal (fun index => withinPartial normal index function))) :
    ∀ first second, first ≠ normal → second ≠ normal →
      ∃ secondPartial : L2D (ball base middleRadius),
        ∃ secondGradient : SpatialIndex → L2D (ball base middleRadius),
          ∃ secondSource : L2D (ball base middleRadius),
            IsLocalWeakSolution operator (ball base middleRadius)
              (WithLp.toLp 2 (Fin.cons secondPartial secondGradient) : H1amb (ball base middleRadius))
              secondSource ∧
            ∀ direction, (secondGradient direction : SpatialPoint → ℝ)
              =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
                thirdField first second direction := by
  let outerUpper := openUpperHalfBall normal base outerRadius
  let innerUpper := openUpperHalfBall normal base radius
  let compact := closedBall base outerRadius ∩ closedUpperHalfSpace normal
  have hcompact : IsCompact compact := (isCompact_closedBall base outerRadius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have houterCompact : outerUpper ⊆ compact := by
    intro point hp
    refine ⟨ball_subset_closedBall hp.1, ?_⟩
    change 0 ≤ point normal
    exact (show 0 < point normal from hp.2).le
  have hinnerOuter : innerUpper ⊆ outerUpper :=
    inter_subset_inter_left _ (ball_subset_ball (hmiddle.trans (hh2.trans houter)).le)
  have hinnerCompact : innerUpper ⊆ compact := hinnerOuter.trans houterCompact
  have hvalueMemUpper : MemLp function 2 (volume.restrict outerUpper) :=
    memLp_of_continuousOn_compact (isOpen_openUpperHalfBall normal base outerRadius).measurableSet
      hcompact houterCompact
      (fun point hp => (hfunction point hp).continuousWithinAt.mono inter_subset_right) 2
  have hgradientContinuous (index : SpatialIndex) : ContinuousOn
      (withinPartial normal index function) compact := by
    intro point hp
    exact (((hfunction point hp).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace normal) one_ne_zero hp.2).clm_apply
        continuousWithinAt_const).mono inter_subset_right
  have hgradientMemUpper (index : SpatialIndex) : MemLp (withinPartial normal index function) 2
      (volume.restrict outerUpper) :=
    memLp_of_continuousOn_compact (isOpen_openUpperHalfBall normal base outerRadius).measurableSet
      hcompact houterCompact (hgradientContinuous index) 2
  let : IsFiniteMeasure (volume.restrict outerUpper) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono houterCompact).trans_lt hcompact.measure_lt_top⟩
  have hsourceMemUpper : MemLp source 2 (volume.restrict outerUpper) :=
    sourceData.value_top.mono_exponent (by simp)
  have hvalueMem := memLp_signedExtension_on_ball normal 1 outerRadius base hbase hvalueMemUpper
  have hgradientMem (index : SpatialIndex) := memLp_signedExtension_on_ball normal
    (reflectionSign normal index) outerRadius base hbase (hgradientMemUpper index)
  have hsourceMem := memLp_signedExtension_on_ball normal 1 outerRadius base hbase hsourceMemUpper
  let valueClass := hvalueMem.toLp (evenExtension normal function)
  let gradientClass (index : SpatialIndex) := (hgradientMem index).toLp
    (gradientExtension normal (fun index => withinPartial normal index function) index)
  let sourceClass := hsourceMem.toLp (evenExtension normal source)
  have hweakGradient := reflected_weak_gradient_of_C1Within normal base hbase outerRadius function hfunction
  have hgradientClass (index : SpatialIndex) : HasWeakDerivOn (ball base outerRadius) index
      valueClass (gradientClass index) :=
    hasWeakDerivOn_of_hasWeakGradOn_toLp hvalueMem hgradientMem hweakGradient index
  have hsolutionClass : LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
      sourceClass valueClass (fun index => gradientClass index) :=
    localWeakSol_congr_representatives operator hvalueMem.coeFn_toLp.symm hsourceMem.coeFn_toLp.symm
      (fun index => (hgradientMem index).coeFn_toLp.symm) hsolution
  have hgradientInnerMem (index : SpatialIndex) : MemLp (withinPartial normal index function) 2
      (volume.restrict innerUpper) :=
    (hgradientMemUpper index).mono_measure (Measure.restrict_mono hinnerOuter le_rfl)
  let upperGradient (index : SpatialIndex) := (hgradientInnerMem index).toLp
    (withinPartial normal index function)
  let upperHessian (first second : SpatialIndex) :=
    (hhessianL2 second first).toLp (hessian second first)
  let upperThird (direction first second : SpatialIndex) :=
    (hthirdL2 second first direction).toLp (thirdField second first direction)
  have hupperGradientRep (index : SpatialIndex) : (gradientClass index : SpatialPoint → ℝ)
      =ᵐ[volume.restrict innerUpper] upperGradient index := by
    have hrestricted := ae_restrict_of_ae_restrict_of_subset
      (hinnerOuter.trans inter_subset_left) (hgradientMem index).coeFn_toLp
    filter_upwards [hrestricted, (hgradientInnerMem index).coeFn_toLp,
      ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
      with point hclass hupper hp
    change gradientClass index point =
      signedExtension normal (reflectionSign normal index) (withinPartial normal index function) point at hclass
    change upperGradient index point = withinPartial normal index function point at hupper
    exact hclass.trans ((signedExtension_of_nonneg normal _ _
      (show 0 < point normal from hp.2).le).trans hupper.symm)
  have hupperHessian (first second : SpatialIndex) : HasWeakDerivOn innerUpper first
      (upperGradient second) (upperHessian first second) :=
    hasWeakDerivOn_of_hasWeakGradOn_toLp (hgradientInnerMem second)
      (fun direction => hhessianL2 second direction) (hhessian second) first
  have hupperThird (direction first second : SpatialIndex) : HasWeakDerivOn innerUpper direction
      (upperHessian first second) (upperThird direction first second) :=
    hasWeakDerivOn_of_hasWeakGradOn_toLp (hhessianL2 second first)
      (fun direction => hthirdL2 second first direction) (hthird second first) direction
  have hassembled := exists_second_equations_of_reflected_H1_and_upper_H3 operator hoperator
    htransport hzeroth normal base hbase hradius hmiddle hh2 houter matrix hregular hmixed hop
    source sourceData valueClass sourceClass gradientClass hsourceMem.coeFn_toLp hgradientClass hsolutionClass
    upperGradient upperHessian upperThird hupperGradientRep hupperHessian hupperThird
  intro first second hfirstTangent hsecondTangent
  obtain ⟨secondPartial, secondGradient, secondSource, hsecondSolution, hagree⟩ :=
    hassembled first second hfirstTangent hsecondTangent
  refine ⟨secondPartial, secondGradient, secondSource, hsecondSolution, ?_⟩
  intro direction
  exact (hagree direction).trans (hthirdL2 first second direction).coeFn_toLp

end JSPPenrose.BoundaryH4
