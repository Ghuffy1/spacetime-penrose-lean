module

public import JSPPenrose.HalfBallSourceH2
public import JSPPenrose.LocalNormalFourthCoefficientData
public import JSPPenrose.SecondTangentialWeakEquation
public import JSPPenrose.SourceH2Iterated

/-!
The boundary H4 assembly from genuine H3 fields, an H2 source, and the
second tangential weak equations. The fourth derivatives are obtained by
the Lipschitz H2 estimate on the second equations and by normal recovery.
All derivative indices in this file are ordered outermost first.

Deriving the second tangential equations from the actual one-sided metric
and the semilinear equation is a separate input. The input does not assume
any fourth derivative of the solution.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff

namespace JSPPenrose.BoundaryH4

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection JSPPenrose.NormalFourthDerivative

theorem exists_iterated_H4_of_twice_tangential
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (principal coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (coefficients : NormalFourthDerivative.Local.Coefficients normal base radius
      principal coefficientDerivative)
    (function source : L2D (openUpperHalfBall normal base radius))
    (sourceFirst sourceSecond gradient : SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (hessian : SpatialIndex → SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (third : SpatialIndex → SpatialIndex → SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (hfunction : ∀ direction, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction function (gradient direction))
    (hsourceFirst : ∀ direction, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction source (sourceFirst direction))
    (hsourceSecond : ∀ direction, HasWeakDerivOn (openUpperHalfBall normal base radius)
      normal (sourceFirst direction) (sourceSecond direction))
    (hgradient : ∀ direction row, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction (gradient row) (hessian direction row))
    (hthird : ∀ direction row column, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction (hessian row column) (third direction row column))
    (hknown : ∀ first second, first ≠ normal → second ≠ normal → ∀ last direction,
      ∃ fourth : L2D (openUpperHalfBall normal base radius),
        HasWeakDerivOn (openUpperHalfBall normal base radius) direction
          (third last first second) fourth)
    (hequation : ∀ᵐ point ∂(volume.restrict (openUpperHalfBall normal base radius)),
      source point + ∑ row, ∑ column,
        (coefficientDerivative row column point * gradient row point +
          principal row column point * hessian column row point) = 0) :
    Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) 4 function) := by
  classical
  let upper := openUpperHalfBall normal base radius
  have hopen : IsOpen upper := isOpen_openUpperHalfBall normal base radius
  have hhessianSymmetric := BoundaryH3.weak_hessian_symmetric_on_open hopen
    function gradient hessian hfunction hgradient
  obtain ⟨hswapFirst, hswapLast⟩ := third_eq_of_permutation hopen
    gradient hessian third hgradient hhessianSymmetric hthird
  have hknownNormal : ∀ direction row column, AtLeastTwoTangential normal direction row column →
      ∃ fourth : L2D upper, HasWeakDerivOn upper normal (third direction row column) fourth :=
    known_fourth_of_twice_tangential_H2 normal hopen gradient hessian third hgradient
      hhessianSymmetric hthird (fun first second hfirst hsecond direction =>
        hknown first second hfirst hsecond normal direction)
  obtain ⟨htangentNormal, hpureNormal⟩ :=
    NormalFourthDerivative.Local.exists_pure_normal_fourth_from_twice_tangential
      normal base hbase radius hradius principal coefficientDerivative coefficients
      source sourceFirst sourceSecond gradient hessian third hsourceFirst hsourceSecond
      hgradient hhessianSymmetric hthird hknownNormal hequation
  have hpermute (first second last : SpatialIndex) :
      third first second last = third last first second := by
    rw [hswapLast first second last, hswapFirst first last second]
  have hnormal (first second last : SpatialIndex) :
      ∃ fourth : L2D upper, HasWeakDerivOn upper normal (third first second last) fourth := by
    by_cases hfirst : first = normal
    · subst first
      by_cases hsecond : second = normal
      · subst second
        by_cases hlast : last = normal
        · subst last
          exact hpureNormal
        · obtain ⟨fourth, hfourth⟩ := htangentNormal last hlast
          refine ⟨fourth, ?_⟩
          simpa only [hpermute normal normal last] using hfourth
      · by_cases hlast : last = normal
        · subst last
          obtain ⟨fourth, hfourth⟩ := htangentNormal second hsecond
          refine ⟨fourth, ?_⟩
          simpa only [hswapFirst normal second normal] using hfourth
        · exact hknownNormal normal second last (Or.inr (Or.inr ⟨hsecond, hlast⟩))
    · by_cases hsecond : second = normal
      · subst second
        by_cases hlast : last = normal
        · subst last
          exact htangentNormal first hfirst
        · exact hknownNormal first normal last (Or.inr (Or.inl ⟨hfirst, hlast⟩))
      · exact hknownNormal first second last (Or.inl ⟨hfirst, hsecond⟩)
  have hnormalFirst (direction second last : SpatialIndex) :
      ∃ fourth : L2D upper, HasWeakDerivOn upper direction (third normal second last) fourth := by
    obtain ⟨fourth, hfourth⟩ := hnormal direction second last
    exact ⟨fourth, weakDerivOn_commute direction normal (hthird direction second last)
      (hthird normal second last) hfourth⟩
  have hfourth (direction first second last : SpatialIndex) :
      ∃ fourth : L2D upper, HasWeakDerivOn upper direction (third first second last) fourth := by
    by_cases hfirst : first = normal
    · subst first
      exact hnormalFirst direction second last
    · by_cases hsecond : second = normal
      · subst second
        obtain ⟨fourth, hfourth⟩ := hnormalFirst direction first last
        refine ⟨fourth, ?_⟩
        simpa only [hswapFirst first normal last] using hfourth
      · by_cases hlast : last = normal
        · subst last
          obtain ⟨fourth, hfourth⟩ := hnormalFirst direction first second
          refine ⟨fourth, ?_⟩
          simpa only [hpermute first second normal] using hfourth
        · obtain ⟨fourth, hfourth⟩ := hknown second last hsecond hlast first direction
          exact ⟨fourth, hfourth⟩
  choose fourth hfourth using hfourth
  let thirdData (first second last : SpatialIndex) :
      HasIteratedWeakDerivOn upper 1 (third first second last) :=
    HasIteratedWeakDerivOn.ofDeriv (fun direction => hfourth direction first second last)
      (fun direction => HasIteratedWeakDerivOn.zero (fourth direction first second last))
  let hessianData (second last : SpatialIndex) : HasIteratedWeakDerivOn upper 2 (hessian second last) :=
    HasIteratedWeakDerivOn.ofDeriv (fun first => hthird first second last)
      (fun first => thirdData first second last)
  let gradientData (last : SpatialIndex) : HasIteratedWeakDerivOn upper 3 (gradient last) :=
    HasIteratedWeakDerivOn.ofDeriv (fun second => hgradient second last)
      (fun second => hessianData second last)
  exact ⟨HasIteratedWeakDerivOn.ofDeriv hfunction gradientData⟩

theorem exists_iterated_H4_of_second_equations
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius outerRadius : ℝ) (hradius : 0 ≤ radius) (hradii : radius < outerRadius)
    (principal coefficientDerivative : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (coefficients : NormalFourthDerivative.Local.Coefficients normal base radius
      principal coefficientDerivative)
    (function source : L2D (openUpperHalfBall normal base radius))
    (sourceFirst sourceSecond gradient : SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (hessian : SpatialIndex → SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (third : SpatialIndex → SpatialIndex → SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (hfunction : ∀ direction, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction function (gradient direction))
    (hsourceFirst : ∀ direction, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction source (sourceFirst direction))
    (hsourceSecond : ∀ direction, HasWeakDerivOn (openUpperHalfBall normal base radius)
      normal (sourceFirst direction) (sourceSecond direction))
    (hgradient : ∀ direction row, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction (gradient row) (hessian direction row))
    (hthird : ∀ direction row column, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction (hessian row column) (third direction row column))
    (hsecondEquation : ∀ first second, first ≠ normal → second ≠ normal →
      ∃ secondPartial : L2D (ball base outerRadius),
        ∃ secondGradient : SpatialIndex → L2D (ball base outerRadius),
          ∃ secondSource : L2D (ball base outerRadius),
            IsLocalWeakSolution operator (ball base outerRadius)
              (WithLp.toLp 2 (Fin.cons secondPartial secondGradient) : H1amb (ball base outerRadius))
              secondSource ∧
            ∀ direction, (secondGradient direction : SpatialPoint → ℝ)
              =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] third direction first second)
    (hequation : ∀ᵐ point ∂(volume.restrict (openUpperHalfBall normal base radius)),
      source point + ∑ row, ∑ column,
        (coefficientDerivative row column point * gradient row point +
          principal row column point * hessian column row point) = 0) :
    Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) 4 function) := by
  have hknown : ∀ first second, first ≠ normal → second ≠ normal → ∀ last direction,
      ∃ fourth : L2D (openUpperHalfBall normal base radius),
        HasWeakDerivOn (openUpperHalfBall normal base radius) direction
          (third last first second) fourth := by
    intro first second hfirst hsecond last direction
    obtain ⟨secondPartial, secondGradient, secondSource, hsolution, hagree⟩ :=
      hsecondEquation first second hfirst hsecond
    obtain ⟨constant, _, hestimate⟩ := BoundaryH3.exists_fourth_weak_derivatives_of_second_equation
      operator hoperator isOpen_ball (closedBall base radius) (isCompact_closedBall base radius)
      (closedBall_subset_ball hradii)
    obtain ⟨fourth, hfourth, _⟩ := hestimate secondPartial secondGradient secondSource hsolution direction last
    let upper := openUpperHalfBall normal base radius
    have hsubset : upper ⊆ closedBall base radius :=
      (inter_subset_left : upper ⊆ ball base radius).trans ball_subset_closedBall
    have hrestricted :
        (restrictL2 (Ω := closedBall base radius)
          (extendL2 isOpen_ball.measurableSet (secondGradient last)) : SpatialPoint → ℝ)
          =ᵐ[volume.restrict upper] third last first second := by
      have hrestriction :
          (restrictL2 (Ω := closedBall base radius)
            (extendL2 isOpen_ball.measurableSet (secondGradient last)) : SpatialPoint → ℝ)
            =ᵐ[volume.restrict upper] (secondGradient last : SpatialPoint → ℝ) :=
        ae_restrict_of_ae_restrict_of_subset hsubset
          (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet
            isClosed_closedBall.measurableSet (closedBall_subset_ball hradii) (secondGradient last))
      exact hrestriction.trans (hagree last)
    let restrictedFourth := restrictL2 (Ω := upper) (extendL2 isClosed_closedBall.measurableSet fourth)
    refine ⟨restrictedFourth, ?_⟩
    apply BoundaryH3.weakDerivOn_of_hasWeakDerivAlong (Subset.rfl : upper ⊆ upper) direction
      Filter.EventuallyEq.rfl
      (coeFn_restrictL2_extendL2_of_subset isClosed_closedBall.measurableSet
        (isOpen_openUpperHalfBall normal base radius).measurableSet hsubset fourth)
    exact weakDerivativeOn_restrict_of_ae_eq hsubset direction hrestricted hfourth
  exact exists_iterated_H4_of_twice_tangential normal base hbase radius hradius principal
    coefficientDerivative coefficients function source sourceFirst sourceSecond gradient hessian third
    hfunction hsourceFirst hsourceSecond hgradient hthird hknown hequation

theorem exists_iterated_H4_of_reflected_second_equations
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius outerRadius : ℝ) (hradius : 0 ≤ radius) (hradii : radius < outerRadius)
    (principal : TensorField)
    (hprincipal : ∀ row column, ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 3 (fun other => principal other row column)
        (closedUpperHalfSpace normal) point)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hpositive : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ellipticity ≤ principal point normal normal)
    (hoperator_eq : ∀ point ∈ ball base outerRadius,
      operator.a point = reflectedMatrix normal principal point)
    (function source : L2D (openUpperHalfBall normal base radius))
    (sourceFirst sourceSecond gradient : SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (hessian : SpatialIndex → SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (third : SpatialIndex → SpatialIndex → SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (hfunction : ∀ direction, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction function (gradient direction))
    (hsourceFirst : ∀ direction, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction source (sourceFirst direction))
    (hsourceSecond : ∀ direction, HasWeakDerivOn (openUpperHalfBall normal base radius)
      normal (sourceFirst direction) (sourceSecond direction))
    (hgradient : ∀ direction row, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction (gradient row) (hessian direction row))
    (hthird : ∀ direction row column, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction (hessian row column) (third direction row column))
    (hsolution : LocalWeakSol (openUpperHalfBall normal base radius)
      operator.a (fun _ _ => 0) (fun _ => 0) source function (fun index => gradient index))
    (hsecondEquation : ∀ first second, first ≠ normal → second ≠ normal →
      ∃ secondPartial : L2D (ball base outerRadius),
        ∃ secondGradient : SpatialIndex → L2D (ball base outerRadius),
          ∃ secondSource : L2D (ball base outerRadius),
            IsLocalWeakSolution operator (ball base outerRadius)
              (WithLp.toLp 2 (Fin.cons secondPartial secondGradient) : H1amb (ball base outerRadius))
              secondSource ∧
            ∀ direction, (secondGradient direction : SpatialPoint → ℝ)
              =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] third direction first second) :
    Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) 4 function) := by
  obtain ⟨coefficients⟩ := NormalFourthDerivative.Local.exists_coefficients_of_oneSided_C3
    normal base hbase radius hradius principal hprincipal ellipticity hellipticity hpositive
  have hequation := BoundaryH3.weak_equation_expanded_ae
    (isOpen_openUpperHalfBall normal base radius) operator hoperator function source gradient hessian
    hgradient hsolution
  have hcoefficient (row column : SpatialIndex) :
      (fun point => operator.a point row column)
        =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
          (fun point => principal point row column) := by
    filter_upwards [ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
      with point hpoint
    rw [hoperator_eq point (ball_subset_ball hradii.le hpoint.1)]
    exact signedExtension_of_nonneg normal _ _ (show 0 ≤ point normal from hpoint.2.le)
  have hderivative (row column : SpatialIndex) :
      coeffDa operator.toEllipticCoeff column row column
        =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
          withinPartial normal column (fun point => principal point row column) := by
    filter_upwards [ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
      with point hpoint
    have hlocal : (fun other => operator.a other row column) =ᶠ[𝓝 point]
        (fun other => principal other row column) := by
      filter_upwards [isOpen_ball.mem_nhds (ball_subset_ball hradii.le hpoint.1),
        (isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous).mem_nhds hpoint.2]
        with other hball hupper
      rw [hoperator_eq other hball]
      exact signedExtension_of_nonneg normal _ _ hupper.le
    change fderiv ℝ (fun other => operator.a other row column) point
      (EuclideanSpace.single column 1) = _
    rw [hlocal.fderiv_eq, withinPartial_eq_partialDerivative normal column _ hpoint.2]
    rfl
  have hactualEquation : ∀ᵐ point ∂(volume.restrict (openUpperHalfBall normal base radius)),
      source point + ∑ row, ∑ column,
        (withinPartial normal column (fun other => principal other row column) point * gradient row point +
          principal point row column * hessian column row point) = 0 := by
    filter_upwards [hequation, Filter.eventually_all.mpr (fun row =>
      Filter.eventually_all.mpr (hcoefficient row)), Filter.eventually_all.mpr (fun row =>
        Filter.eventually_all.mpr (hderivative row))] with point hequation hcoefficient hderivative
    simpa only [hcoefficient, hderivative] using hequation
  exact exists_iterated_H4_of_second_equations operator hoperator normal base hbase
    radius outerRadius hradius hradii (fun row column point => principal point row column)
    (fun row column => withinPartial normal column (fun point => principal point row column))
    coefficients function source sourceFirst sourceSecond gradient hessian third
    hfunction hsourceFirst hsourceSecond hgradient hthird hsecondEquation hactualEquation

theorem exists_iterated_H4_of_reflected_scalarH2Data
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius outerRadius : ℝ) (hradius : 0 ≤ radius) (hradii : radius < outerRadius)
    (principal : TensorField)
    (hprincipal : ∀ row column, ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 3 (fun other => principal other row column)
        (closedUpperHalfSpace normal) point)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hpositive : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ellipticity ≤ principal point normal normal)
    (hoperator_eq : ∀ point ∈ ball base outerRadius,
      operator.a point = reflectedMatrix normal principal point)
    (function source : L2D (openUpperHalfBall normal base radius))
    (sourceData : WeakRegularizedSource.ScalarH2Data (openUpperHalfBall normal base radius)
      (isOpen_openUpperHalfBall normal base radius) source)
    (gradient : SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (hessian : SpatialIndex → SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (third : SpatialIndex → SpatialIndex → SpatialIndex → L2D (openUpperHalfBall normal base radius))
    (hfunction : ∀ direction, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction function (gradient direction))
    (hgradient : ∀ direction row, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction (gradient row) (hessian direction row))
    (hthird : ∀ direction row column, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction (hessian row column) (third direction row column))
    (hsolution : LocalWeakSol (openUpperHalfBall normal base radius)
      operator.a (fun _ _ => 0) (fun _ => 0) source function (fun index => gradient index))
    (hsecondEquation : ∀ first second, first ≠ normal → second ≠ normal →
      ∃ secondPartial : L2D (ball base outerRadius),
        ∃ secondGradient : SpatialIndex → L2D (ball base outerRadius),
          ∃ secondSource : L2D (ball base outerRadius),
            IsLocalWeakSolution operator (ball base outerRadius)
              (WithLp.toLp 2 (Fin.cons secondPartial secondGradient) : H1amb (ball base outerRadius))
              secondSource ∧
            ∀ direction, (secondGradient direction : SpatialPoint → ℝ)
              =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] third direction first second) :
    Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) 4 function) := by
  let upper := openUpperHalfBall normal base radius
  let : IsFiniteMeasure (volume.restrict upper) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show upper ⊆ closedBall base radius from
      inter_subset_left.trans ball_subset_closedBall)).trans_lt (isCompact_closedBall base radius).measure_lt_top⟩
  obtain ⟨hsource, sourceDerivatives, _, _, _⟩ :=
    WeakRegularizedSource.exists_iterated_H2_of_scalarH2Data upper
      (isOpen_openUpperHalfBall normal base radius) source sourceData
  have hsourceClass : hsource.toLp source = source := Lp.ext hsource.coeFn_toLp
  let sourceFirst (direction : SpatialIndex) := sourceDerivatives.D [direction]
  let sourceSecond (direction : SpatialIndex) := sourceDerivatives.D [normal, direction]
  have hsourceFirst (direction : SpatialIndex) :
      HasWeakDerivOn upper direction source (sourceFirst direction) := by
    have h := sourceDerivatives.D_step direction [] (by simp)
    have hnil : sourceDerivatives.D [] = source :=
      sourceDerivatives.D_nil.trans hsourceClass
    change HasWeakDerivOn upper direction (sourceDerivatives.D []) (sourceFirst direction) at h
    rw [hnil] at h
    exact h
  have hsourceSecond (direction : SpatialIndex) :
      HasWeakDerivOn upper normal (sourceFirst direction) (sourceSecond direction) :=
    sourceDerivatives.D_step normal [direction] (by simp)
  exact exists_iterated_H4_of_reflected_second_equations operator hoperator normal base hbase
    radius outerRadius hradius hradii principal hprincipal ellipticity hellipticity hpositive hoperator_eq
    function source sourceFirst sourceSecond gradient hessian third
    hfunction hsourceFirst hsourceSecond hgradient hthird hsolution hsecondEquation

end JSPPenrose.BoundaryH4
