module

public import JSPPenrose.TangentialDifferentiatedWeakSolution
public import JSPPenrose.WeakH1EvenExtension
public import EllipticPdes.Regularity.Local.InteriorH2Lip

/-!
A second tangential differentiation of the weak equation uses a weak
derivative of its first forcing in the selected direction. The first
forcing is differentiated as an actual L2 sum of bounded coefficients
times the gradient and Hessian. The directional derivative of that
forcing supplies the next elliptic equation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal

namespace JSPPenrose.BoundaryH3

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

variable {region : Set SpatialPoint}

private theorem integral_L2_add_mul
    (first second : L2D region) {test : SpatialPoint → ℝ}
    (htest : ContDiff ℝ (⊤ : ℕ∞) test) (hsupport : HasCompactSupport test) :
    (∫ point in region, (first + second) point * test point) =
      (∫ point in region, first point * test point) +
        ∫ point in region, second point * test point := by
  have hrepresentative : (fun point => (first + second) point * test point)
      =ᵐ[volume.restrict region] (fun point => first point * test point + second point * test point) := by
    filter_upwards [Lp.coeFn_add first second] with point hpoint
    rw [hpoint, Pi.add_apply, add_mul]
  rw [integral_congr_ae hrepresentative]
  exact integral_add (integrable_mul_testFn first htest hsupport)
    (integrable_mul_testFn second htest hsupport)

private theorem weakDerivOn_add_L2
    (direction : SpatialIndex) {first firstDerivative second secondDerivative : L2D region}
    (hfirst : HasWeakDerivOn region direction first firstDerivative)
    (hsecond : HasWeakDerivOn region direction second secondDerivative) :
    HasWeakDerivOn region direction (first + second) (firstDerivative + secondDerivative) := by
  intro test htest hsupport hsubset
  rw [integral_L2_add_mul first second (contDiff_partialD htest direction)
    (hasCompactSupport_partialD hsupport direction),
    integral_L2_add_mul firstDerivative secondDerivative htest hsupport,
    hfirst test htest hsupport hsubset, hsecond test htest hsupport hsubset]
  ring

private theorem integral_L2_sum_mul
    {I : Type*} [Fintype I] (terms : I → L2D region) {test : SpatialPoint → ℝ}
    (htest : ContDiff ℝ (⊤ : ℕ∞) test) (hsupport : HasCompactSupport test) :
    (∫ point in region, (∑ index, terms index) point * test point) =
      ∑ index, ∫ point in region, terms index point * test point := by
  have hrepresentative : (fun point => (∑ index, terms index) point * test point)
      =ᵐ[volume.restrict region] (fun point => ∑ index, terms index point * test point) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ terms] with point hpoint
    rw [hpoint, Finset.sum_mul]
  rw [integral_congr_ae hrepresentative]
  exact integral_finsetSum _ (fun index _ => integrable_mul_testFn (terms index) htest hsupport)

private theorem weakDerivOn_sum_L2
    {I : Type*} [Fintype I] (direction : SpatialIndex) (terms derivatives : I → L2D region)
    (hderivatives : ∀ index, HasWeakDerivOn region direction (terms index) (derivatives index)) :
    HasWeakDerivOn region direction (∑ index, terms index) (∑ index, derivatives index) := by
  intro test htest hsupport hsubset
  rw [integral_L2_sum_mul terms (contDiff_partialD htest direction)
    (hasCompactSupport_partialD hsupport direction),
    integral_L2_sum_mul derivatives htest hsupport]
  simp_rw [hderivatives _ test htest hsupport hsubset]
  simp only [Finset.sum_neg_distrib]

/-- Differentiate the first commutator source using only its selected
tangential weak derivative. The multiplier pairs may be independently
extended bounded fields that agree with the local coefficient derivatives. -/
theorem exists_commutator_source_directional_derivative
    (direction : SpatialIndex)
    (firstCoefficient secondCoefficient firstDerivative secondDerivative :
      SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hfirstPair : ∀ row column, WeakBddPair direction
      (firstCoefficient row column) (firstDerivative row column))
    (hsecondPair : ∀ row column, WeakBddPair direction
      (secondCoefficient row column) (secondDerivative row column))
    (firstBound secondBound firstDerivativeBound secondDerivativeBound : ℝ)
    (hfirstBound : ∀ row column, ∀ᵐ point ∂volume,
      |firstCoefficient row column point| ≤ firstBound)
    (hsecondBound : ∀ row column, ∀ᵐ point ∂volume,
      |secondCoefficient row column point| ≤ secondBound)
    (hfirstDerivativeBound : ∀ row column, ∀ᵐ point ∂volume,
      |firstDerivative row column point| ≤ firstDerivativeBound)
    (hsecondDerivativeBound : ∀ row column, ∀ᵐ point ∂volume,
      |secondDerivative row column point| ≤ secondDerivativeBound)
    (gradient : SpatialIndex → L2D region)
    (hessian directionalThird : SpatialIndex → SpatialIndex → L2D region)
    (sourceDerivative sourceSecond firstSource : L2D region)
    (hgradient : ∀ row, HasWeakDerivOn region direction (gradient row) (hessian direction row))
    (hhessian : ∀ row column, HasWeakDerivOn region direction
      (hessian column row) (directionalThird column row))
    (hsource : HasWeakDerivOn region direction sourceDerivative sourceSecond)
    (hfirstSource : firstSource =ᵐ[volume.restrict region] (fun point =>
      sourceDerivative point + ∑ row, ∑ column,
        (secondCoefficient row column point * gradient row point +
          firstCoefficient row column point * hessian column row point))) :
    ∃ firstSourceDerivative : L2D region,
      firstSourceDerivative =ᵐ[volume.restrict region] (fun point =>
        sourceSecond point + ∑ row, ∑ column,
          ((secondDerivative row column point * gradient row point +
            secondCoefficient row column point * hessian direction row point) +
           (firstDerivative row column point * hessian column row point +
            firstCoefficient row column point * directionalThird column row point))) ∧
      HasWeakDerivOn region direction firstSource firstSourceDerivative ∧
      ‖firstSourceDerivative‖ ≤ ‖sourceSecond‖ + ∑ row, ∑ column,
        ((secondDerivativeBound * ‖gradient row‖ + secondBound * ‖hessian direction row‖) +
         (firstDerivativeBound * ‖hessian column row‖ + firstBound * ‖directionalThird column row‖)) := by
  let Pair := SpatialIndex × SpatialIndex
  let firstTerm (pair : Pair) : L2D region :=
    mulCoeffL (hsecondPair pair.1 pair.2).measurable
      (ae_restrict_of_ae (hsecondBound pair.1 pair.2)) (gradient pair.1)
  let secondTerm (pair : Pair) : L2D region :=
    mulCoeffL (hfirstPair pair.1 pair.2).measurable
      (ae_restrict_of_ae (hfirstBound pair.1 pair.2)) (hessian pair.2 pair.1)
  let firstTermDerivative (pair : Pair) : L2D region :=
    mulCoeffL (hsecondPair pair.1 pair.2).measurable_deriv
      (ae_restrict_of_ae (hsecondDerivativeBound pair.1 pair.2)) (gradient pair.1) +
    mulCoeffL (hsecondPair pair.1 pair.2).measurable
      (ae_restrict_of_ae (hsecondBound pair.1 pair.2)) (hessian direction pair.1)
  let secondTermDerivative (pair : Pair) : L2D region :=
    mulCoeffL (hfirstPair pair.1 pair.2).measurable_deriv
      (ae_restrict_of_ae (hfirstDerivativeBound pair.1 pair.2)) (hessian pair.2 pair.1) +
    mulCoeffL (hfirstPair pair.1 pair.2).measurable
      (ae_restrict_of_ae (hfirstBound pair.1 pair.2)) (directionalThird pair.2 pair.1)
  let terms (pair : Pair) := firstTerm pair + secondTerm pair
  let derivatives (pair : Pair) := firstTermDerivative pair + secondTermDerivative pair
  have hfirstTerm (pair : Pair) : firstTerm pair =ᵐ[volume.restrict region]
      (fun point => secondCoefficient pair.1 pair.2 point * gradient pair.1 point) :=
    mulCoeffL_coeFn _ _ _
  have hsecondTerm (pair : Pair) : secondTerm pair =ᵐ[volume.restrict region]
      (fun point => firstCoefficient pair.1 pair.2 point * hessian pair.2 pair.1 point) :=
    mulCoeffL_coeFn _ _ _
  have hfirstTermDerivative (pair : Pair) : firstTermDerivative pair =ᵐ[volume.restrict region]
      (fun point => secondDerivative pair.1 pair.2 point * gradient pair.1 point +
        secondCoefficient pair.1 pair.2 point * hessian direction pair.1 point) :=
    mulCoeffL_add_coeFn _ _ _ _ _ _
  have hsecondTermDerivative (pair : Pair) : secondTermDerivative pair =ᵐ[volume.restrict region]
      (fun point => firstDerivative pair.1 pair.2 point * hessian pair.2 pair.1 point +
        firstCoefficient pair.1 pair.2 point * directionalThird pair.2 pair.1 point) :=
    mulCoeffL_add_coeFn _ _ _ _ _ _
  have hterms (pair : Pair) : terms pair =ᵐ[volume.restrict region] (fun point =>
      secondCoefficient pair.1 pair.2 point * gradient pair.1 point +
        firstCoefficient pair.1 pair.2 point * hessian pair.2 pair.1 point) := by
    filter_upwards [Lp.coeFn_add (firstTerm pair) (secondTerm pair),
      hfirstTerm pair, hsecondTerm pair] with point hadd hfirst hsecond
    change (firstTerm pair + secondTerm pair) point = _
    rw [hadd, Pi.add_apply, hfirst, hsecond]
  have hderivatives (pair : Pair) : derivatives pair =ᵐ[volume.restrict region] (fun point =>
      (secondDerivative pair.1 pair.2 point * gradient pair.1 point +
        secondCoefficient pair.1 pair.2 point * hessian direction pair.1 point) +
      (firstDerivative pair.1 pair.2 point * hessian pair.2 pair.1 point +
        firstCoefficient pair.1 pair.2 point * directionalThird pair.2 pair.1 point)) := by
    filter_upwards [Lp.coeFn_add (firstTermDerivative pair) (secondTermDerivative pair),
      hfirstTermDerivative pair, hsecondTermDerivative pair] with point hadd hfirst hsecond
    change (firstTermDerivative pair + secondTermDerivative pair) point = _
    rw [hadd, Pi.add_apply, hfirst, hsecond]
  have htermsWeak (pair : Pair) : HasWeakDerivOn region direction (terms pair) (derivatives pair) := by
    apply weakDerivOn_add_L2 direction
    · exact HasWeakDerivOn.mul_isWkInfty_left direction (hgradient pair.1)
        (hsecondPair pair.1 pair.2).measurable (hsecondPair pair.1 pair.2).measurable_deriv
        (hsecondPair pair.1 pair.2).hasWeakPartial
        (hsecondBound pair.1 pair.2) (hsecondDerivativeBound pair.1 pair.2)
        (firstTerm pair) (hfirstTerm pair) (firstTermDerivative pair) (hfirstTermDerivative pair)
    · exact HasWeakDerivOn.mul_isWkInfty_left direction (hhessian pair.1 pair.2)
        (hfirstPair pair.1 pair.2).measurable (hfirstPair pair.1 pair.2).measurable_deriv
        (hfirstPair pair.1 pair.2).hasWeakPartial
        (hfirstBound pair.1 pair.2) (hfirstDerivativeBound pair.1 pair.2)
        (secondTerm pair) (hsecondTerm pair) (secondTermDerivative pair) (hsecondTermDerivative pair)
  have hsum : (∑ pair : Pair, terms pair : L2D region) =ᵐ[volume.restrict region]
      (fun point => ∑ row, ∑ column,
        (secondCoefficient row column point * gradient row point +
          firstCoefficient row column point * hessian column row point)) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ terms,
      Filter.eventually_all.mpr hterms] with point hsum hpoint
    rw [hsum]
    have h := Finset.sum_congr (rfl : (Finset.univ : Finset Pair) = Finset.univ)
      (fun pair _ => hpoint pair)
    exact h.trans (Fintype.sum_prod_type _)
  let firstSourceDerivative : L2D region := sourceSecond + ∑ pair : Pair, derivatives pair
  have hderivativeRep : firstSourceDerivative =ᵐ[volume.restrict region] (fun point =>
      sourceSecond point + ∑ row, ∑ column,
        ((secondDerivative row column point * gradient row point +
          secondCoefficient row column point * hessian direction row point) +
         (firstDerivative row column point * hessian column row point +
          firstCoefficient row column point * directionalThird column row point))) := by
    filter_upwards [Lp.coeFn_add sourceSecond (∑ pair : Pair, derivatives pair),
      Lp.coeFn_fun_finsetSum Finset.univ derivatives,
      Filter.eventually_all.mpr hderivatives] with point hadd hsum hpoint
    change (sourceSecond + ∑ pair : Pair, derivatives pair) point = _
    rw [hadd, Pi.add_apply, hsum]
    congr 1
    have h := Finset.sum_congr (rfl : (Finset.univ : Finset Pair) = Finset.univ)
      (fun pair _ => hpoint pair)
    exact h.trans (Fintype.sum_prod_type _)
  have hsourceRep : (sourceDerivative + ∑ pair : Pair, terms pair : L2D region)
      =ᵐ[volume.restrict region] (fun point =>
        sourceDerivative point + ∑ row, ∑ column,
          (secondCoefficient row column point * gradient row point +
            firstCoefficient row column point * hessian column row point)) := by
    filter_upwards [Lp.coeFn_add sourceDerivative (∑ pair : Pair, terms pair), hsum] with point hadd hpoint
    rw [hadd, Pi.add_apply, hpoint]
  have hsourceClass : firstSource = sourceDerivative + ∑ pair : Pair, terms pair :=
    Lp.ext (hfirstSource.trans hsourceRep.symm)
  refine ⟨firstSourceDerivative, hderivativeRep, ?_, ?_⟩
  · rw [hsourceClass]
    exact weakDerivOn_add_L2 direction hsource (weakDerivOn_sum_L2 direction terms derivatives htermsWeak)
  · have htermBound (pair : Pair) :
        ‖derivatives pair‖ ≤
          (secondDerivativeBound * ‖gradient pair.1‖ + secondBound * ‖hessian direction pair.1‖) +
          (firstDerivativeBound * ‖hessian pair.2 pair.1‖ + firstBound * ‖directionalThird pair.2 pair.1‖) := by
      apply (norm_add_le _ _).trans
      apply add_le_add
      · exact (norm_add_le _ _).trans (add_le_add
          (norm_mulCoeffL_le (hsecondPair pair.1 pair.2).measurable_deriv
            (ae_restrict_of_ae (hsecondDerivativeBound pair.1 pair.2)) (gradient pair.1))
          (norm_mulCoeffL_le (hsecondPair pair.1 pair.2).measurable
            (ae_restrict_of_ae (hsecondBound pair.1 pair.2)) (hessian direction pair.1)))
      · exact (norm_add_le _ _).trans (add_le_add
          (norm_mulCoeffL_le (hfirstPair pair.1 pair.2).measurable_deriv
            (ae_restrict_of_ae (hfirstDerivativeBound pair.1 pair.2)) (hessian pair.2 pair.1))
          (norm_mulCoeffL_le (hfirstPair pair.1 pair.2).measurable
            (ae_restrict_of_ae (hfirstBound pair.1 pair.2)) (directionalThird pair.2 pair.1)))
    calc
      ‖firstSourceDerivative‖ ≤ ‖sourceSecond‖ + ‖∑ pair : Pair, derivatives pair‖ :=
        norm_add_le _ _
      _ ≤ ‖sourceSecond‖ + ∑ pair : Pair, ‖derivatives pair‖ :=
        add_le_add_right (norm_sum_le _ _) _
      _ ≤ ‖sourceSecond‖ + ∑ pair : Pair,
          ((secondDerivativeBound * ‖gradient pair.1‖ + secondBound * ‖hessian direction pair.1‖) +
           (firstDerivativeBound * ‖hessian pair.2 pair.1‖ + firstBound * ‖directionalThird pair.2 pair.1‖)) :=
        add_le_add_right (Finset.sum_le_sum fun pair _ => htermBound pair) _
      _ = _ := by rw [Fintype.sum_prod_type]

/-- Apply the first differentiation theorem to an already derived first
equation, after constructing the selected derivative of its commutator
forcing. The result is the equation for the second tangential derivative. -/
theorem exists_second_differentiated_isLocalWeakSolution
    (hregion : IsOpen region)
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (firstDirection secondDirection : SpatialIndex)
    (firstCoefficient secondCoefficient firstDerivative secondDerivative :
      SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hfirstPair : ∀ row column, WeakBddPair secondDirection
      (firstCoefficient row column) (firstDerivative row column))
    (hsecondPair : ∀ row column, WeakBddPair secondDirection
      (secondCoefficient row column) (secondDerivative row column))
    (firstBound secondBound firstDerivativeBound secondDerivativeBound : ℝ)
    (hfirstBound : ∀ row column, ∀ᵐ point ∂volume,
      |firstCoefficient row column point| ≤ firstBound)
    (hsecondBound : ∀ row column, ∀ᵐ point ∂volume,
      |secondCoefficient row column point| ≤ secondBound)
    (hfirstDerivativeBound : ∀ row column, ∀ᵐ point ∂volume,
      |firstDerivative row column point| ≤ firstDerivativeBound)
    (hsecondDerivativeBound : ∀ row column, ∀ᵐ point ∂volume,
      |secondDerivative row column point| ≤ secondDerivativeBound)
    (coefficientNext coefficientNextDivergence : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hcoefficientNext : ∀ row column, coeffDa operator.toEllipticCoeff secondDirection row column
      =ᵐ[volume.restrict region] coefficientNext row column)
    (hcoefficientNextPair : ∀ row column, WeakBddPair column
      (coefficientNext row column) (coefficientNextDivergence row column))
    (nextBound nextDivergenceBound : ℝ)
    (hnextBound : ∀ row column, ∀ᵐ point ∂volume, |coefficientNext row column point| ≤ nextBound)
    (hnextDivergenceBound : ∀ row column, ∀ᵐ point ∂volume,
      |coefficientNextDivergence row column point| ≤ nextDivergenceBound)
    (gradient : SpatialIndex → L2D region)
    (hessian directionalThird firstHessian : SpatialIndex → SpatialIndex → L2D region)
    (sourceDerivative sourceSecond firstSource : L2D region)
    (hgradient : ∀ row column, HasWeakDerivOn region row (gradient column) (hessian row column))
    (hhessian : ∀ row column, HasWeakDerivOn region secondDirection
      (hessian column row) (directionalThird column row))
    (hfirstHessian : ∀ row column, HasWeakDerivOn region row
      (hessian column firstDirection) (firstHessian row column))
    (hsource : HasWeakDerivOn region secondDirection sourceDerivative sourceSecond)
    (hfirstSource : firstSource =ᵐ[volume.restrict region] (fun point =>
      sourceDerivative point + ∑ row, ∑ column,
        (secondCoefficient row column point * gradient row point +
          firstCoefficient row column point * hessian column row point)))
    (hfirstSolution : LocalWeakSol region operator.a operator.b operator.c
      firstSource (gradient firstDirection) (fun index => hessian index firstDirection)) :
    ∃ firstSourceDerivative secondSource : L2D region,
      HasWeakDerivOn region secondDirection firstSource firstSourceDerivative ∧
      ‖firstSourceDerivative‖ ≤ ‖sourceSecond‖ + ∑ row, ∑ column,
        ((secondDerivativeBound * ‖gradient row‖ + secondBound * ‖hessian secondDirection row‖) +
         (firstDerivativeBound * ‖hessian column row‖ + firstBound * ‖directionalThird column row‖)) ∧
      secondSource =ᵐ[volume.restrict region] (fun point =>
        firstSourceDerivative point + ∑ row, ∑ column,
          (coefficientNextDivergence row column point * hessian row firstDirection point +
            coefficientNext row column point * firstHessian column row point)) ∧
      ‖secondSource‖ ≤ ‖firstSourceDerivative‖ + ∑ row, ∑ column,
        (nextDivergenceBound * ‖hessian row firstDirection‖ + nextBound * ‖firstHessian column row‖) ∧
      IsLocalWeakSolution operator region
        (WithLp.toLp 2 (Fin.cons (hessian secondDirection firstDirection)
          (fun index => firstHessian index secondDirection)) : H1amb region) secondSource := by
  obtain ⟨firstSourceDerivative, _, hfirstSourceDerivative, hfirstSourceBound⟩ :=
    exists_commutator_source_directional_derivative secondDirection
      firstCoefficient secondCoefficient firstDerivative secondDerivative hfirstPair hsecondPair
      firstBound secondBound firstDerivativeBound secondDerivativeBound
      hfirstBound hsecondBound hfirstDerivativeBound hsecondDerivativeBound
      gradient hessian directionalThird sourceDerivative sourceSecond firstSource
      (fun row => hgradient secondDirection row) hhessian hsource hfirstSource
  obtain ⟨secondSource, hrepresentation, hbound, hsolution⟩ :=
    exists_differentiated_isLocalWeakSolution hregion operator hoperator htransport hzeroth
      secondDirection coefficientNext coefficientNextDivergence hcoefficientNext hcoefficientNextPair
      nextBound nextDivergenceBound hnextBound hnextDivergenceBound
      (gradient firstDirection) (fun index => hessian index firstDirection) firstHessian
      firstSource firstSourceDerivative
      (fun index => hgradient index firstDirection) hfirstHessian
      hfirstSourceDerivative hfirstSolution
  exact ⟨firstSourceDerivative, secondSource, hfirstSourceDerivative, hfirstSourceBound,
    hrepresentation, hbound, hsolution⟩


/-- The Lipschitz interior estimate applied to the second tangential
equation supplies fourth weak derivatives on a compact inner set. -/
theorem exists_fourth_weak_derivatives_of_second_equation
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (hregion : IsOpen region) (compact : Set SpatialPoint) (hcompact : IsCompact compact)
    (hsubset : compact ⊆ region) :
    ∃ constant ≥ (0 : ℝ), ∀ (secondPartial : L2D region)
      (third : SpatialIndex → L2D region) (source : L2D region),
      IsLocalWeakSolution operator region
        (WithLp.toLp 2 (Fin.cons secondPartial third) : H1amb region) source →
      ∀ first second : SpatialIndex, ∃ fourth : L2D compact,
        HasWeakDerivOn compact first
          (restrictL2 (Ω := compact) (extendL2 hregion.measurableSet (third second))) fourth ∧
        ‖fourth‖ ≤ constant * (‖source‖ + ‖secondPartial‖) := by
  obtain ⟨constant, hnonnegative, hestimate⟩ :=
    interior_H2_estimate_W12_of_isLipCoeff (n := 2) operator hregion hoperator hcompact hsubset
  refine ⟨constant, hnonnegative, ?_⟩
  intro secondPartial third source hsolution first second
  obtain ⟨fourth, hfourth, hbound⟩ := hestimate
    (WithLp.toLp 2 (Fin.cons secondPartial third) : H1amb region) source hsolution first second
  refine ⟨fourth, ?_, ?_⟩
  · simpa only [Fin.cons_succ, PiLp.toLp_apply] using hfourth
  · simpa only [Fin.cons_zero, PiLp.toLp_apply] using hbound

/-- A one-sided H1 field supplies the tangential derivative of its even
extension. Applying this to a first derivative of an H2 source supplies
the sourceSecond input of the preceding theorem. -/
theorem exists_tangential_weak_derivative_of_evenExtension
    (normal direction : SpatialIndex) (htangent : direction ≠ normal)
    (base : SpatialPoint) (hbase : base normal = 0)
    (outerRadius innerRadius : ℝ) (hinner : 0 < innerRadius) (hradii : innerRadius < outerRadius)
    (function : SpatialPoint → ℝ) (derivative : SpatialIndex → SpatialPoint → ℝ)
    (hfunction : MemLp function 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace normal)))
    (hderivative : ∀ index, MemLp (derivative index) 2
      (volume.restrict (ball base outerRadius ∩ upperHalfSpace normal)))
    (hweak : HasWeakGradOn (ball base outerRadius ∩ upperHalfSpace normal) function derivative) :
    ∃ value derivativeValue : L2D (ball base innerRadius),
      value =ᵐ[volume.restrict (ball base innerRadius)] evenExtension normal function ∧
      derivativeValue =ᵐ[volume.restrict (ball base innerRadius)] evenExtension normal (derivative direction) ∧
      HasWeakDerivOn (ball base innerRadius) direction value derivativeValue := by
  have hsubset : ball base innerRadius ∩ upperHalfSpace normal ⊆
      ball base outerRadius ∩ upperHalfSpace normal :=
    inter_subset_inter_left _ (ball_subset_ball hradii.le)
  have hvalue : MemLp (evenExtension normal function) 2 (volume.restrict (ball base innerRadius)) :=
    memLp_signedExtension_on_ball normal 1 innerRadius base hbase
      (hfunction.mono_measure (Measure.restrict_mono hsubset le_rfl))
  have hgradient (index : SpatialIndex) : MemLp (gradientExtension normal derivative index) 2
      (volume.restrict (ball base innerRadius)) :=
    memLp_signedExtension_on_ball normal (reflectionSign normal index) innerRadius base hbase
      ((hderivative index).mono_measure (Measure.restrict_mono hsubset le_rfl))
  have hweakExtension := hasWeakGradOn_evenExtension_on_innerBall normal base hbase
    outerRadius innerRadius hinner hradii hfunction hderivative hweak
  have hsign : gradientExtension normal derivative direction = evenExtension normal (derivative direction) := by
    simp only [gradientExtension, evenExtension, reflectionSign, ite_eq_right htangent]
  let value := hvalue.toLp (evenExtension normal function)
  let derivativeValue := (hgradient direction).toLp (gradientExtension normal derivative direction)
  refine ⟨value, derivativeValue, hvalue.coeFn_toLp, ?_, ?_⟩
  · have hrepresentative : (derivativeValue : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base innerRadius)]
        gradientExtension normal derivative direction := (hgradient direction).coeFn_toLp
    exact hrepresentative.trans (Eventually.of_forall fun point => congrFun hsign point)
  · intro test htest hsupport htestRegion
    have h := hweakExtension test htest hsupport htestRegion direction
    have hvalueIntegral :
        (∫ point in ball base innerRadius, value point * partialD direction test point) =
          ∫ point in ball base innerRadius, evenExtension normal function point * partialD direction test point := by
      apply integral_congr_ae
      filter_upwards [hvalue.coeFn_toLp] with point hpoint
      rw [hpoint]
    have hderivativeIntegral :
        (∫ point in ball base innerRadius, derivativeValue point * test point) =
          ∫ point in ball base innerRadius, gradientExtension normal derivative direction point * test point := by
      apply integral_congr_ae
      filter_upwards [(hgradient direction).coeFn_toLp] with point hpoint
      rw [hpoint]
    rw [hvalueIntegral, hderivativeIntegral]
    exact h


/-- Two tangential derivatives of a one-sided H2 source become genuine
L2 weak derivatives of its even extension on the smaller full ball. -/
theorem exists_tangential_second_derivative_of_evenExtension
    (normal firstDirection secondDirection : SpatialIndex)
    (hfirst : firstDirection ≠ normal) (hsecond : secondDirection ≠ normal)
    (base : SpatialPoint) (hbase : base normal = 0)
    (outerRadius innerRadius : ℝ) (hinner : 0 < innerRadius) (hradii : innerRadius < outerRadius)
    (function : SpatialPoint → ℝ) (first second : SpatialIndex → SpatialPoint → ℝ)
    (hfunction : MemLp function 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace normal)))
    (hfirstMem : ∀ index, MemLp (first index) 2
      (volume.restrict (ball base outerRadius ∩ upperHalfSpace normal)))
    (hsecondMem : ∀ index, MemLp (second index) 2
      (volume.restrict (ball base outerRadius ∩ upperHalfSpace normal)))
    (hweak : HasWeakGradOn (ball base outerRadius ∩ upperHalfSpace normal) function first)
    (hweakFirst : HasWeakGradOn (ball base outerRadius ∩ upperHalfSpace normal)
      (first firstDirection) second) :
    ∃ value firstValue secondValue : L2D (ball base innerRadius),
      value =ᵐ[volume.restrict (ball base innerRadius)] evenExtension normal function ∧
      firstValue =ᵐ[volume.restrict (ball base innerRadius)] evenExtension normal (first firstDirection) ∧
      secondValue =ᵐ[volume.restrict (ball base innerRadius)] evenExtension normal (second secondDirection) ∧
      HasWeakDerivOn (ball base innerRadius) firstDirection value firstValue ∧
      HasWeakDerivOn (ball base innerRadius) secondDirection firstValue secondValue := by
  obtain ⟨value, firstValue, hvalue, hfirstValue, hfirstWeak⟩ :=
    exists_tangential_weak_derivative_of_evenExtension normal firstDirection hfirst base hbase
      outerRadius innerRadius hinner hradii function first hfunction hfirstMem hweak
  obtain ⟨firstValue', secondValue, hfirstValue', hsecondValue, hsecondWeak⟩ :=
    exists_tangential_weak_derivative_of_evenExtension normal secondDirection hsecond base hbase
      outerRadius innerRadius hinner hradii (first firstDirection) second
      (hfirstMem firstDirection) hsecondMem hweakFirst
  have hsame : firstValue' = firstValue := Lp.ext (hfirstValue'.trans hfirstValue.symm)
  rw [hsame] at hsecondWeak
  exact ⟨value, firstValue, secondValue, hvalue, hfirstValue, hsecondValue, hfirstWeak, hsecondWeak⟩

end JSPPenrose.BoundaryH3
