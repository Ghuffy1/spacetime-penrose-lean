module

public import JSPPenrose.TangentialDifferentiatedWeakSolution
public import JSPPenrose.BoundaryScalarH2

/-!
Quantitative weak third derivatives from the differentiated divergence
equation. The elliptic operator and its coefficient derivative bounds are
fixed before the scalar, its weak derivatives, and the common L2 bound.

For reflected boundary coefficients, the direction supplied to these
theorems is tangential. The local coefficient derivative representation and
the bounded weak derivative pair are the hypotheses needed to differentiate
in that direction. Each returned field differentiates an actual weak
Hessian component.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology NNReal ENNReal

namespace JSPPenrose.BoundaryH3

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem hasWeakDerivAlong_commute_of_second
    {region : Set SpatialPoint} (first second : SpatialIndex)
    {function firstDerivative secondDerivative third : SpatialPoint → ℝ}
    (hfirst : HasWeakDerivAlong volume (EuclideanSpace.single first 1)
      region function firstDerivative)
    (hsecond : HasWeakDerivAlong volume (EuclideanSpace.single second 1)
      region function secondDerivative)
    (hthird : HasWeakDerivAlong volume (EuclideanSpace.single second 1)
      region firstDerivative third) :
    HasWeakDerivAlong volume (EuclideanSpace.single first 1)
      region secondDerivative third := by
  intro test htest hsupport hsubset
  obtain ⟨hfirstTest, hfirstSupport, hfirstSubset⟩ := isTest_partialD htest hsupport hsubset first
  obtain ⟨hsecondTest, hsecondSupport, hsecondSubset⟩ := isTest_partialD htest hsupport hsubset second
  have h1 := hsecond (partialD first test) hfirstTest hfirstSupport hfirstSubset
  have h2 := hfirst (partialD second test) hsecondTest hsecondSupport hsecondSubset
  have h3 := hthird test htest hsupport hsubset
  change (∫ point in region, function point * partialD second (partialD first test) point) =
    -(∫ point in region, secondDerivative point * partialD first test point) at h1
  change (∫ point in region, function point * partialD first (partialD second test) point) =
    -(∫ point in region, firstDerivative point * partialD second test point) at h2
  change (∫ point in region, firstDerivative point * partialD second test point) =
    -(∫ point in region, third point * test point) at h3
  change (∫ point in region, secondDerivative point * partialD first test point) =
    -(∫ point in region, third point * test point)
  rw [partialD_partialD_swap htest first second] at h1
  linarith only [h1, h2, h3]

theorem exists_directional_third_weak_derivatives_on_compact
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    {region compact : Set SpatialPoint} (hregion : IsOpen region)
    (hcompact : IsCompact compact) (hsubset : compact ⊆ region)
    (firstBound secondBound : ℝ) :
    ∃ constant ≥ (0 : ℝ), ∀ (direction : SpatialIndex)
      (firstCoefficient secondCoefficient : SpatialIndex → SpatialIndex → SpatialPoint → ℝ),
      (∀ row column, coeffDa operator.toEllipticCoeff direction row column
        =ᵐ[volume.restrict region] firstCoefficient row column) →
      (∀ row column, WeakBddPair column (firstCoefficient row column)
        (secondCoefficient row column)) →
      (∀ row column, ∀ᵐ point ∂volume, |firstCoefficient row column point| ≤ firstBound) →
      (∀ row column, ∀ᵐ point ∂volume, |secondCoefficient row column point| ≤ secondBound) →
      ∀ (function : L2D region) (gradient : SpatialIndex → L2D region)
        (hessian : SpatialIndex → SpatialIndex → L2D region)
        (source sourceDerivative : L2D region),
      (∀ index, HasWeakDerivOn region index function (gradient index)) →
      (∀ first second, HasWeakDerivOn region first (gradient second) (hessian first second)) →
      HasWeakDerivOn region direction source sourceDerivative →
      LocalWeakSol region operator.a operator.b operator.c source function (fun index => gradient index) →
      ∀ first last : SpatialIndex, ∃ third : L2D compact,
        HasWeakDerivOn compact last
          (restrictL2 (Ω := compact) (extendL2 hregion.measurableSet (hessian first direction)))
          third ∧
        ‖third‖ ≤ constant * (‖sourceDerivative‖ +
          (∑ row, ∑ column, (secondBound * ‖gradient row‖ + firstBound * ‖hessian column row‖)) +
          ‖gradient direction‖) := by
  obtain ⟨constant, hnonnegative, hestimate⟩ :=
    interior_H2_estimate_W12_of_isLipCoeff (n := 2) operator hregion hoperator hcompact hsubset
  refine ⟨constant, hnonnegative, ?_⟩
  intro direction firstCoefficient secondCoefficient hfirst hsecond hfirstBound hsecondBound
    function gradient hessian source sourceDerivative hgradient hhessian hsource hsolution
  obtain ⟨differentiatedSource, _, hforcing, hdifferentiated⟩ :=
    exists_differentiated_isLocalWeakSolution hregion operator hoperator htransport hzeroth
      direction firstCoefficient secondCoefficient hfirst hsecond firstBound secondBound
      hfirstBound hsecondBound function gradient hessian source sourceDerivative
      hgradient hhessian hsource hsolution
  let differentiated : H1amb region := WithLp.toLp 2
    (Fin.cons (gradient direction) (fun index => hessian index direction))
  have hdifferentiatedSolution :
      IsLocalWeakSolution operator region differentiated differentiatedSource := hdifferentiated
  intro first last
  obtain ⟨third, hthird, hnorm⟩ :=
    hestimate differentiated differentiatedSource hdifferentiatedSolution last first
  have hcomponent : differentiated first.succ = hessian first direction := rfl
  have hvalue : differentiated 0 = gradient direction := rfl
  refine ⟨third, ?_, ?_⟩
  · simpa only [hcomponent] using hthird
  · calc
      ‖third‖ ≤ constant * (‖differentiatedSource‖ + ‖gradient direction‖) := by
        simpa only [hvalue] using hnorm
      _ ≤ constant * (‖sourceDerivative‖ +
          (∑ row, ∑ column, (secondBound * ‖gradient row‖ + firstBound * ‖hessian column row‖)) +
          ‖gradient direction‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hforcing le_rfl) hnonnegative

theorem exists_uniform_directional_third_weak_derivatives_on_compact
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    {region compact : Set SpatialPoint} (hregion : IsOpen region)
    (hcompact : IsCompact compact) (hsubset : compact ⊆ region)
    (firstBound secondBound : ℝ) (hfirstNonnegative : 0 ≤ firstBound)
    (hsecondNonnegative : 0 ≤ secondBound) :
    ∃ constant ≥ (0 : ℝ), ∀ (direction : SpatialIndex)
      (firstCoefficient secondCoefficient : SpatialIndex → SpatialIndex → SpatialPoint → ℝ),
      (∀ row column, coeffDa operator.toEllipticCoeff direction row column
        =ᵐ[volume.restrict region] firstCoefficient row column) →
      (∀ row column, WeakBddPair column (firstCoefficient row column)
        (secondCoefficient row column)) →
      (∀ row column, ∀ᵐ point ∂volume, |firstCoefficient row column point| ≤ firstBound) →
      (∀ row column, ∀ᵐ point ∂volume, |secondCoefficient row column point| ≤ secondBound) →
      ∀ (function : L2D region) (gradient : SpatialIndex → L2D region)
        (hessian : SpatialIndex → SpatialIndex → L2D region)
        (source sourceDerivative : L2D region) (bound : ℝ),
      (∀ index, HasWeakDerivOn region index function (gradient index)) →
      (∀ first second, HasWeakDerivOn region first (gradient second) (hessian first second)) →
      HasWeakDerivOn region direction source sourceDerivative →
      LocalWeakSol region operator.a operator.b operator.c source function (fun index => gradient index) →
      (∀ index, ‖gradient index‖ ≤ bound) →
      (∀ first second, ‖hessian first second‖ ≤ bound) →
      ‖sourceDerivative‖ ≤ bound →
      ∀ first last : SpatialIndex, ∃ third : L2D compact,
        HasWeakDerivOn compact last
          (restrictL2 (Ω := compact) (extendL2 hregion.measurableSet (hessian first direction)))
          third ∧
        ‖third‖ ≤ constant * bound := by
  obtain ⟨h2Constant, hnonnegative, hestimate⟩ :=
    exists_directional_third_weak_derivatives_on_compact operator hoperator htransport hzeroth
      hregion hcompact hsubset firstBound secondBound
  refine ⟨h2Constant * (2 + 9 * (firstBound + secondBound)),
    mul_nonneg hnonnegative (by positivity), ?_⟩
  intro direction firstCoefficient secondCoefficient hfirst hsecond hfirstBound hsecondBound
    function gradient hessian source sourceDerivative bound hgradient hhessian hsource hsolution
    hgradientBound hhessianBound hsourceBound first last
  obtain ⟨third, hthird, hnorm⟩ :=
    hestimate direction firstCoefficient secondCoefficient hfirst hsecond hfirstBound hsecondBound
      function gradient hessian source sourceDerivative hgradient hhessian hsource hsolution first last
  have hterm (row column : SpatialIndex) :
      secondBound * ‖gradient row‖ + firstBound * ‖hessian column row‖ ≤
        (firstBound + secondBound) * bound := by
    calc
      secondBound * ‖gradient row‖ + firstBound * ‖hessian column row‖ ≤
          secondBound * bound + firstBound * bound :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hgradientBound row) hsecondNonnegative)
          (mul_le_mul_of_nonneg_left (hhessianBound column row) hfirstNonnegative)
      _ = (firstBound + secondBound) * bound := by ring
  have hsum :
      (∑ row, ∑ column, (secondBound * ‖gradient row‖ + firstBound * ‖hessian column row‖)) ≤
        9 * (firstBound + secondBound) * bound := by
    calc
      (∑ row, ∑ column, (secondBound * ‖gradient row‖ + firstBound * ‖hessian column row‖)) ≤
          ∑ row : SpatialIndex, ∑ column : SpatialIndex, (firstBound + secondBound) * bound :=
        Finset.sum_le_sum fun row _ => Finset.sum_le_sum fun column _ => hterm row column
      _ = 9 * (firstBound + secondBound) * bound := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  refine ⟨third, hthird, ?_⟩
  calc
    ‖third‖ ≤ h2Constant * (‖sourceDerivative‖ +
        (∑ row, ∑ column, (secondBound * ‖gradient row‖ + firstBound * ‖hessian column row‖)) +
        ‖gradient direction‖) := hnorm
    _ ≤ h2Constant * (bound + 9 * (firstBound + secondBound) * bound + bound) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hsourceBound hsum) (hgradientBound direction)) hnonnegative
    _ = (h2Constant * (2 + 9 * (firstBound + secondBound))) * bound := by ring

theorem exists_uniform_directional_third_weak_derivatives_on_ball
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (base : SpatialPoint) {radius outerRadius : ℝ} (hradii : radius < outerRadius)
    (firstBound secondBound : ℝ) (hfirstNonnegative : 0 ≤ firstBound)
    (hsecondNonnegative : 0 ≤ secondBound) :
    ∃ constant ≥ (0 : ℝ), ∀ (direction : SpatialIndex)
      (firstCoefficient secondCoefficient : SpatialIndex → SpatialIndex → SpatialPoint → ℝ),
      (∀ row column, coeffDa operator.toEllipticCoeff direction row column
        =ᵐ[volume.restrict (ball base outerRadius)] firstCoefficient row column) →
      (∀ row column, WeakBddPair column (firstCoefficient row column)
        (secondCoefficient row column)) →
      (∀ row column, ∀ᵐ point ∂volume, |firstCoefficient row column point| ≤ firstBound) →
      (∀ row column, ∀ᵐ point ∂volume, |secondCoefficient row column point| ≤ secondBound) →
      ∀ (function : L2D (ball base outerRadius))
        (gradient : SpatialIndex → L2D (ball base outerRadius))
        (hessian : SpatialIndex → SpatialIndex → L2D (ball base outerRadius))
        (source sourceDerivative : L2D (ball base outerRadius)) (bound : ℝ),
      (∀ index, HasWeakDerivOn (ball base outerRadius) index function (gradient index)) →
      (∀ first second, HasWeakDerivOn (ball base outerRadius) first
        (gradient second) (hessian first second)) →
      HasWeakDerivOn (ball base outerRadius) direction source sourceDerivative →
      LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c source function
        (fun index => gradient index) →
      (∀ index, ‖gradient index‖ ≤ bound) →
      (∀ first second, ‖hessian first second‖ ≤ bound) →
      ‖sourceDerivative‖ ≤ bound →
      ∀ first last : SpatialIndex, ∃ third : L2D (closedBall base radius),
        HasWeakDerivOn (closedBall base radius) last
          (restrictL2 (Ω := closedBall base radius)
            (extendL2 isOpen_ball.measurableSet (hessian first direction))) third ∧
        HasWeakDerivAlong volume (EuclideanSpace.single last 1) (ball base radius)
          (hessian first direction : SpatialPoint → ℝ) (third : SpatialPoint → ℝ) ∧
        HasWeakDerivAlong volume (EuclideanSpace.single direction 1) (ball base radius)
          (hessian first last : SpatialPoint → ℝ) (third : SpatialPoint → ℝ) ∧
        ‖third‖ ≤ constant * bound := by
  have hsubset : closedBall base radius ⊆ ball base outerRadius := closedBall_subset_ball hradii
  obtain ⟨constant, hnonnegative, hestimate⟩ :=
    exists_uniform_directional_third_weak_derivatives_on_compact
      operator hoperator htransport hzeroth isOpen_ball (isCompact_closedBall base radius)
      hsubset firstBound secondBound hfirstNonnegative hsecondNonnegative
  refine ⟨constant, hnonnegative, ?_⟩
  intro direction firstCoefficient secondCoefficient hfirst hsecond hfirstBound hsecondBound
    function gradient hessian source sourceDerivative bound hgradient hhessian hsource hsolution
    hgradientBound hhessianBound hsourceBound first last
  obtain ⟨third, hthird, hnorm⟩ :=
    hestimate direction firstCoefficient secondCoefficient hfirst hsecond hfirstBound hsecondBound
      function gradient hessian source sourceDerivative bound hgradient hhessian hsource hsolution
      hgradientBound hhessianBound hsourceBound first last
  have hsymmetry := weak_hessian_symmetric_on_open isOpen_ball
    function gradient hessian hgradient hhessian
  have hballSubset : ball base radius ⊆ ball base outerRadius := ball_subset_ball hradii.le
  have hrepresentative :
      (restrictL2 (Ω := closedBall base radius)
        (extendL2 isOpen_ball.measurableSet (hessian first direction)) : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball base radius)] (hessian first direction : SpatialPoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet
        (isCompact_closedBall base radius).isClosed.measurableSet hsubset (hessian first direction))
  have hlast := weakDerivativeOn_restrict_of_ae_eq
    ball_subset_closedBall last hrepresentative hthird
  have hgradientFirst : (gradient first : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] (gradient first : SpatialPoint → ℝ) :=
    Filter.EventuallyEq.rfl
  have hdirectionGradient : HasWeakDerivAlong volume (EuclideanSpace.single direction 1)
      (ball base radius) (gradient first : SpatialPoint → ℝ)
      (hessian first direction : SpatialPoint → ℝ) := by
    have h := weakDerivativeOn_restrict_of_ae_eq
      hballSubset direction hgradientFirst (hhessian direction first)
    simpa only [hsymmetry direction first] using h
  have hlastGradient : HasWeakDerivAlong volume (EuclideanSpace.single last 1)
      (ball base radius) (gradient first : SpatialPoint → ℝ)
      (hessian first last : SpatialPoint → ℝ) := by
    have h := weakDerivativeOn_restrict_of_ae_eq
      hballSubset last hgradientFirst (hhessian last first)
    simpa only [hsymmetry last first] using h
  exact ⟨third, hthird, hlast,
    hasWeakDerivAlong_commute_of_second direction last hdirectionGradient hlastGradient hlast, hnorm⟩

theorem third_weak_derivative_of_hessian_representation
    {region compact target : Set SpatialPoint} (hregion : IsOpen region)
    (hcompact : MeasurableSet compact) (hsubset : compact ⊆ region) (htarget : target ⊆ compact)
    (direction : SpatialIndex) {hessian : L2D region} {third : L2D compact}
    {representedHessian : SpatialPoint → ℝ}
    (hrepresentation : (hessian : SpatialPoint → ℝ)
      =ᵐ[volume.restrict target] representedHessian)
    (hthird : HasWeakDerivOn compact direction
      (restrictL2 (Ω := compact) (extendL2 hregion.measurableSet hessian)) third) :
    HasWeakDerivAlong volume (EuclideanSpace.single direction 1) target representedHessian
      (third : SpatialPoint → ℝ) := by
  have hrestricted :
      (restrictL2 (Ω := compact) (extendL2 hregion.measurableSet hessian) : SpatialPoint → ℝ)
        =ᵐ[volume.restrict target] (hessian : SpatialPoint → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset htarget
      (coeFn_restrictL2_extendL2_of_subset hregion.measurableSet hcompact hsubset hessian)
  exact weakDerivativeOn_restrict_of_ae_eq htarget direction
    (hrestricted.trans hrepresentation) hthird

end JSPPenrose.BoundaryH3
