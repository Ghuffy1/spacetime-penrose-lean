module

public import JSPPenrose.NormalFourthDerivative
public import JSPPenrose.BoundaryThirdDerivativeCoefficients

/-!
One-sided C3 coefficients for normal fourth-derivative recovery.

The recovery arguments below are local versions of the arguments in
`NormalFourthDerivative`. A multiplier has a globally bounded weak derivative
whose restriction agrees with the chosen first jet. The chosen first jet has
its own Lipschitz extension, and its normal derivative is taken globally.
This supplies the two successive product rules on the upper half-ball.

The weighted-sum and quotient proofs adapt the existing project proofs in
`NormalFourthDerivative` and `WeakNormalRecovery` without changing their
integral identities or their norm bounds.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal

namespace JSPPenrose.NormalFourthDerivative.Local

open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NeumannReflection JSPPenrose.WeakNormalRecovery

variable {dimension : ℕ} {region : Set (CoordinateSpace dimension)}

/-- A global bounded multiplier whose genuine weak derivative agrees with
the specified derivative on the region used by the equation. -/
structure LocalWeakBddPair (region : Set (CoordinateSpace dimension))
    (direction : Fin dimension) (weight derivative : CoordinateSpace dimension → ℝ) : Prop where
  measurable : Measurable weight
  measurable_deriv : Measurable derivative
  global_pair : ∃ globalDerivative : CoordinateSpace dimension → ℝ,
    WeakBddPair direction weight globalDerivative ∧
      globalDerivative =ᵐ[volume.restrict region] derivative

theorem LocalWeakBddPair.of_global
    {direction : Fin dimension} {weight derivative : CoordinateSpace dimension → ℝ}
    (pair : WeakBddPair direction weight derivative) :
    LocalWeakBddPair region direction weight derivative :=
  ⟨pair.measurable, pair.measurable_deriv, derivative, pair, Filter.EventuallyEq.rfl⟩

theorem LocalWeakBddPair.of_lipschitz
    {direction : Fin dimension} {weight derivative : CoordinateSpace dimension → ℝ}
    {constant : ℝ≥0} (hlipschitz : LipschitzWith constant weight)
    (hbound : ∃ bound : ℝ, ∀ᵐ point ∂volume, |weight point| ≤ bound)
    (hmeasurable : Measurable derivative)
    (hequal : partialD direction weight =ᵐ[volume.restrict region] derivative) :
    LocalWeakBddPair region direction weight derivative :=
  ⟨hlipschitz.continuous.measurable, hmeasurable, partialD direction weight,
    BoundaryH3.weakBddPair_of_lipschitz direction hlipschitz hbound, hequal⟩

private theorem integral_finsetSum_mul {I : Type*} [Fintype I]
    (terms : I → L2D region) {test : CoordinateSpace dimension → ℝ}
    (htest : ContDiff ℝ (⊤ : ℕ∞) test) (hsupport : HasCompactSupport test) :
    (∫ point in region, (∑ index, terms index) point * test point) =
      ∑ index, ∫ point in region, terms index point * test point := by
  have hpointwise : (fun point => (∑ index, terms index) point * test point)
      =ᵐ[volume.restrict region] fun point => ∑ index, terms index point * test point := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ terms] with point hpoint
    rw [hpoint, Finset.sum_mul]
  rw [integral_congr_ae hpointwise]
  exact integral_finsetSum _ (fun index _ => integrable_mul_testFn (terms index) htest hsupport)

private theorem weakDerivOn_finsetSum {I : Type*} [Fintype I]
    (direction : Fin dimension) (terms derivatives : I → L2D region)
    (hderivatives : ∀ index, HasWeakDerivOn region direction (terms index) (derivatives index)) :
    HasWeakDerivOn region direction (∑ index, terms index) (∑ index, derivatives index) := by
  intro test htest hsupport hsubset
  rw [integral_finsetSum_mul terms (contDiff_partialD htest direction)
    (hasCompactSupport_partialD hsupport direction),
    integral_finsetSum_mul derivatives htest hsupport]
  simp_rw [hderivatives _ test htest hsupport hsubset]
  simp only [Finset.sum_neg_distrib]

theorem exists_weighted_sum_weak_derivative
    {I : Type*} [Fintype I] (direction : Fin dimension)
    (weights weightDerivatives : I → CoordinateSpace dimension → ℝ)
    (weightBounds derivativeBounds : I → ℝ)
    (hpairs : ∀ index, LocalWeakBddPair region direction (weights index) (weightDerivatives index))
    (hweightBounds : ∀ index, ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |weights index point| ≤ weightBounds index)
    (hderivativeBounds : ∀ index, ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |weightDerivatives index point| ≤ derivativeBounds index)
    (terms derivatives : I → L2D region)
    (hderivatives : ∀ index, HasWeakDerivOn region direction (terms index) (derivatives index)) :
    ∃ weighted weightedDerivative : L2D region,
      weighted =ᵐ[volume.restrict region]
        (fun point => ∑ index, weights index point * terms index point) ∧
      weightedDerivative =ᵐ[volume.restrict region]
        (fun point => ∑ index, (weightDerivatives index point * terms index point +
          weights index point * derivatives index point)) ∧
      HasWeakDerivOn region direction weighted weightedDerivative ∧
      ‖weightedDerivative‖ ≤ ∑ index,
        (derivativeBounds index * ‖terms index‖ + weightBounds index * ‖derivatives index‖) := by
  classical
  let weighted : I → L2D region := fun index =>
    mulCoeffL (hpairs index).measurable (ae_restrict_of_ae (hweightBounds index)) (terms index)
  let differentiated : I → L2D region := fun index =>
    mulCoeffL (hpairs index).measurable_deriv (ae_restrict_of_ae (hderivativeBounds index))
      (terms index) +
    mulCoeffL (hpairs index).measurable (ae_restrict_of_ae (hweightBounds index)) (derivatives index)
  have hweighted (index : I) : weighted index =ᵐ[volume.restrict region]
      fun point => weights index point * terms index point := mulCoeffL_coeFn _ _ _
  have hdifferentiated (index : I) : differentiated index =ᵐ[volume.restrict region]
      fun point => weightDerivatives index point * terms index point +
        weights index point * derivatives index point := mulCoeffL_add_coeFn _ _ _ _ _ _
  have hweak (index : I) :
      HasWeakDerivOn region direction (weighted index) (differentiated index) := by
    obtain ⟨_globalDerivative, hglobalPair, hagree⟩ := (hpairs index).global_pair
    obtain ⟨_globalBound, hglobalBound⟩ := hglobalPair.bdd_deriv
    apply HasWeakDerivOn.mul_isWkInfty_left direction (hderivatives index)
      hglobalPair.measurable hglobalPair.measurable_deriv hglobalPair.hasWeakPartial
      (hweightBounds index) hglobalBound
      (weighted index) (hweighted index) (differentiated index)
    filter_upwards [hdifferentiated index, hagree] with point hpoint hequal
    rw [hpoint, hequal]
  refine ⟨∑ index, weighted index, ∑ index, differentiated index, ?_, ?_,
    weakDerivOn_finsetSum direction weighted differentiated hweak, ?_⟩
  · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ weighted,
      Filter.eventually_all.mpr hweighted] with point hsum hpoint
    rw [hsum]
    exact Finset.sum_congr rfl fun index _ => hpoint index
  · filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ differentiated,
      Filter.eventually_all.mpr hdifferentiated] with point hsum hpoint
    rw [hsum]
    exact Finset.sum_congr rfl fun index _ => hpoint index
  · refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro index _
    exact (norm_add_le _ _).trans (add_le_add
      (norm_mulCoeffL_le (hpairs index).measurable_deriv
        (ae_restrict_of_ae (hderivativeBounds index)) (terms index))
      (norm_mulCoeffL_le (hpairs index).measurable
        (ae_restrict_of_ae (hweightBounds index)) (derivatives index)))

/-- Local upper-side C1 regularity and positivity of the diagonal coefficient
suffice for the same weighted-sum recovery on an open upper half-ball. -/
theorem exists_normal_weak_derivative_of_local_weighted_sum
    {I : Type*} [Fintype I] (normal : Fin dimension)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (coefficient : CoordinateSpace dimension → ℝ)
    (ellipticity normalBound : ℝ) (hellipticity : 0 < ellipticity)
    (hcoefficient : ∀ point ∈ Metric.closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 coefficient (closedUpperHalfSpace normal) point)
    (hpositive : ∀ point ∈ Metric.closedBall base radius ∩ closedUpperHalfSpace normal,
      ellipticity ≤ coefficient point)
    (hnormalBound : ∀ point ∈ Metric.closedBall base radius ∩ closedUpperHalfSpace normal,
      |withinPartial normal normal coefficient point| ≤ normalBound)
    (weights weightDerivatives : I → CoordinateSpace dimension → ℝ)
    (weightBounds derivativeBounds : I → ℝ)
    (hpairs : ∀ index, LocalWeakBddPair (openUpperHalfBall normal base radius)
      normal (weights index) (weightDerivatives index))
    (hweightBounds : ∀ index, ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |weights index point| ≤ weightBounds index)
    (hderivativeBounds : ∀ index, ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |weightDerivatives index point| ≤ derivativeBounds index)
    (unknown : L2D (openUpperHalfBall normal base radius))
    (terms derivatives : I → L2D (openUpperHalfBall normal base radius))
    (hderivatives : ∀ index, HasWeakDerivOn (openUpperHalfBall normal base radius)
      normal (terms index) (derivatives index))
    (hequation : (fun point => coefficient point * unknown point)
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        (fun point => ∑ index, weights index point * terms index point)) :
    ∃ recovered : L2D (openUpperHalfBall normal base radius),
      HasWeakDerivOn (openUpperHalfBall normal base radius) normal unknown recovered ∧
      recovered =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] (fun point =>
        ((∑ index : I, (weightDerivatives index point * terms index point +
          weights index point * derivatives index point)) -
            partialD normal coefficient point * unknown point) / coefficient point) ∧
      ‖recovered‖ ≤ ellipticity⁻¹ *
        (∑ index : I, (derivativeBounds index * ‖terms index‖ + weightBounds index * ‖derivatives index‖)) +
          normalBound / ellipticity * ‖unknown‖ := by
  obtain ⟨weighted, weightedDerivative, hweighted, hweightedDerivative, hweak, hnorm⟩ :=
    exists_weighted_sum_weak_derivative normal weights weightDerivatives weightBounds derivativeBounds
      hpairs hweightBounds hderivativeBounds terms derivatives hderivatives
  obtain ⟨recovered, hrecovered, hrepresentation, hnormRecovered⟩ :=
    exists_hasWeakDerivOn_of_mul_upperHalfBall normal normal base hbase radius hradius
      coefficient ellipticity normalBound hellipticity hcoefficient hpositive hnormalBound
      (hweighted.trans hequation.symm) hweak
  refine ⟨recovered, hrecovered, hrepresentation.trans ?_, ?_⟩
  · filter_upwards [hweightedDerivative] with point hpoint
    rw [hpoint]
  · exact hnormRecovered.trans (add_le_add
      (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hellipticity.le)) le_rfl)

theorem exists_second_weak_derivative_of_weighted_identity
    {I : Type*} [Fintype I] (normal direction : Fin dimension)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (diagonal : CoordinateSpace dimension → ℝ)
    (ellipticity normalBound directionBound : ℝ) (hellipticity : 0 < ellipticity)
    (hdiagonal : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 diagonal (closedUpperHalfSpace normal) point)
    (hpositive : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ellipticity ≤ diagonal point)
    (hnormalBound : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      |withinPartial normal normal diagonal point| ≤ normalBound)
    (hdirectionBound : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      |withinPartial normal direction diagonal point| ≤ directionBound)
    (negativeDiagonalFirst negativeDiagonalMixed : CoordinateSpace dimension → ℝ)
    (diagonalFirstBound diagonalMixedBound : ℝ)
    (hdiagonalPair : WeakBddPair normal negativeDiagonalFirst negativeDiagonalMixed)
    (hdiagonalFirst : negativeDiagonalFirst
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        (fun point => -partialD direction diagonal point))
    (hdiagonalFirstBound : ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |negativeDiagonalFirst point| ≤ diagonalFirstBound)
    (hdiagonalMixedBound : ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |negativeDiagonalMixed point| ≤ diagonalMixedBound)
    (weights weightsDirection weightsNormal weightsMixed : I → CoordinateSpace dimension → ℝ)
    (weightBounds directionBounds normalBounds mixedBounds : I → ℝ)
    (hpairsDirection : ∀ index, LocalWeakBddPair (openUpperHalfBall normal base radius) direction (weights index) (weightsDirection index))
    (hpairsNormal : ∀ index, LocalWeakBddPair (openUpperHalfBall normal base radius) normal (weights index) (weightsNormal index))
    (hpairsMixed : ∀ index, WeakBddPair normal (weightsDirection index) (weightsMixed index))
    (hweightBounds : ∀ index, ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |weights index point| ≤ weightBounds index)
    (hdirectionBounds : ∀ index, ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |weightsDirection index point| ≤ directionBounds index)
    (hnormalBounds : ∀ index, ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |weightsNormal index point| ≤ normalBounds index)
    (hmixedBounds : ∀ index, ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |weightsMixed index point| ≤ mixedBounds index)
    (unknown unknownDirection unknownNormal : L2D (openUpperHalfBall normal base radius))
    (terms termsDirection termsNormal termsMixed :
      I → L2D (openUpperHalfBall normal base radius))
    (hunknownDirection : HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction unknown unknownDirection)
    (hunknownNormal : HasWeakDerivOn (openUpperHalfBall normal base radius)
      normal unknown unknownNormal)
    (htermsDirection : ∀ index, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction (terms index) (termsDirection index))
    (htermsNormal : ∀ index, HasWeakDerivOn (openUpperHalfBall normal base radius)
      normal (terms index) (termsNormal index))
    (htermsMixed : ∀ index, HasWeakDerivOn (openUpperHalfBall normal base radius)
      normal (termsDirection index) (termsMixed index))
    (hequation : (fun point => diagonal point * unknown point)
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        (fun point => ∑ index, weights index point * terms index point)) :
    ∃ recovered : L2D (openUpperHalfBall normal base radius),
      HasWeakDerivOn (openUpperHalfBall normal base radius) normal unknownDirection recovered ∧
      ‖recovered‖ ≤ ellipticity⁻¹ *
        (diagonalMixedBound * ‖unknown‖ + diagonalFirstBound * ‖unknownNormal‖ +
          ∑ index, (mixedBounds index * ‖terms index‖ +
            directionBounds index * ‖termsNormal index‖) +
          ∑ index, (normalBounds index * ‖termsDirection index‖ +
            weightBounds index * ‖termsMixed index‖)) +
        normalBound / ellipticity * ‖unknownDirection‖ := by
  classical
  obtain ⟨weighted, weightedDirection, hweighted, hweightedDirection, hweightedWeak, _⟩ :=
    exists_weighted_sum_weak_derivative direction weights weightsDirection weightBounds directionBounds
      hpairsDirection hweightBounds hdirectionBounds terms termsDirection htermsDirection
  obtain ⟨firstRecovered, hfirstRecovered, hfirstRepresentation, _⟩ :=
    exists_hasWeakDerivOn_of_mul_upperHalfBall normal direction base hbase radius hradius
      diagonal ellipticity directionBound hellipticity hdiagonal hpositive hdirectionBound
      (hweighted.trans hequation.symm) hweightedWeak
  have hfirstEqual : firstRecovered = unknownDirection :=
    weakDerivOn_unique_of_isOpen (isOpen_openUpperHalfBall normal base radius)
      direction hfirstRecovered hunknownDirection
  rw [hfirstEqual] at hfirstRepresentation
  let nextWeights := differentiatedWeights negativeDiagonalFirst weights weightsDirection
  let nextDerivatives := differentiatedWeights negativeDiagonalMixed weightsNormal weightsMixed
  let nextBounds := differentiatedBounds diagonalFirstBound weightBounds directionBounds
  let nextDerivativeBounds := differentiatedBounds diagonalMixedBound normalBounds mixedBounds
  let nextTerms := differentiatedTerms unknown terms termsDirection
  let nextTermDerivatives := differentiatedTerms unknownNormal termsNormal termsMixed
  have hnextPair : ∀ index, LocalWeakBddPair (openUpperHalfBall normal base radius)
      normal (nextWeights index) (nextDerivatives index) := by
    intro index
    rcases index with _sourceTerm | index | index
    · exact LocalWeakBddPair.of_global hdiagonalPair
    · exact LocalWeakBddPair.of_global (hpairsMixed index)
    · exact hpairsNormal index
  have hnextBound : ∀ index, ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |nextWeights index point| ≤ nextBounds index := by
    intro index
    rcases index with _sourceTerm | index | index
    · exact hdiagonalFirstBound
    · exact hdirectionBounds index
    · exact hweightBounds index
  have hnextDerivativeBound : ∀ index, ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |nextDerivatives index point| ≤ nextDerivativeBounds index := by
    intro index
    rcases index with _sourceTerm | index | index
    · exact hdiagonalMixedBound
    · exact hmixedBounds index
    · exact hnormalBounds index
  have hnextTerms : ∀ index, HasWeakDerivOn (openUpperHalfBall normal base radius)
      normal (nextTerms index) (nextTermDerivatives index) := by
    intro index
    rcases index with _sourceTerm | index | index
    · exact hunknownNormal
    · exact htermsNormal index
    · exact htermsMixed index
  have hnextEquation : (fun point => diagonal point * unknownDirection point)
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        (fun point => ∑ index, nextWeights index point * nextTerms index point) := by
    filter_upwards [hfirstRepresentation, hweightedDirection, hdiagonalFirst,
      ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
      with point hfirst hweighted hdiagonalAt hpoint
    have hclosed : point ∈ closedBall base radius ∩ closedUpperHalfSpace normal := by
      refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
      change 0 ≤ point normal
      exact (show 0 < point normal from hpoint.2).le
    have hnonzero : diagonal point ≠ 0 :=
      (lt_of_lt_of_le hellipticity (hpositive point hclosed)).ne'
    rw [hweighted] at hfirst
    have hmultiplied : diagonal point * unknownDirection point =
        (∑ index, (weightsDirection index point * terms index point +
          weights index point * termsDirection index point)) -
            partialD direction diagonal point * unknown point := by
      rw [hfirst]
      field_simp [hnonzero]
    simp only [nextWeights, nextTerms, differentiatedWeights, differentiatedTerms,
      Fintype.sum_sum_type, Fintype.sum_unique, hdiagonalAt, neg_mul]
    rw [hmultiplied, Finset.sum_add_distrib]
    ring
  obtain ⟨recovered, hweak, _, hnorm⟩ :=
    exists_normal_weak_derivative_of_local_weighted_sum normal base hbase radius hradius
      diagonal ellipticity normalBound hellipticity hdiagonal hpositive hnormalBound
      nextWeights nextDerivatives nextBounds nextDerivativeBounds
      hnextPair hnextBound hnextDerivativeBound unknownDirection nextTerms nextTermDerivatives
      hnextTerms hnextEquation
  refine ⟨recovered, hweak, ?_⟩
  simpa only [nextBounds, nextDerivativeBounds, nextTerms, nextTermDerivatives,
    differentiatedBounds, differentiatedTerms, Fintype.sum_sum_type, Fintype.sum_unique,
    add_assoc] using hnorm

/-- The direction is tangential in the first application and normal in the
second. The only fourth derivative inputs are `termsMixed` on the right
side of the isolated equation. In particular the recovered component is
absent from this input family. -/
theorem exists_fourth_derivative_of_expanded_equation
    (normal direction : Fin dimension)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (principal coefficientDerivative : Fin dimension → Fin dimension → CoordinateSpace dimension → ℝ)
    (ellipticity normalBound directionBound : ℝ) (hellipticity : 0 < ellipticity)
    (hdiagonal : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 (principal normal normal) (closedUpperHalfSpace normal) point)
    (hpositive : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ellipticity ≤ principal normal normal point)
    (hnormalBound : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      |withinPartial normal normal (principal normal normal) point| ≤ normalBound)
    (hdirectionBound : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      |withinPartial normal direction (principal normal normal) point| ≤ directionBound)
    (negativeDiagonalFirst negativeDiagonalMixed : CoordinateSpace dimension → ℝ)
    (diagonalFirstBound diagonalMixedBound : ℝ)
    (hdiagonalPair : WeakBddPair normal negativeDiagonalFirst negativeDiagonalMixed)
    (hdiagonalFirst : negativeDiagonalFirst
      =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        (fun point => -partialD direction (principal normal normal) point))
    (hdiagonalFirstBound : ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |negativeDiagonalFirst point| ≤ diagonalFirstBound)
    (hdiagonalMixedBound : ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |negativeDiagonalMixed point| ≤ diagonalMixedBound)
    (weights weightsDirection weightsNormal weightsMixed :
      NormalRecoveryTerm normal → CoordinateSpace dimension → ℝ)
    (weightBounds directionBounds normalBounds mixedBounds : NormalRecoveryTerm normal → ℝ)
    (hpairsDirection : ∀ index, LocalWeakBddPair (openUpperHalfBall normal base radius) direction (weights index) (weightsDirection index))
    (hpairsNormal : ∀ index, LocalWeakBddPair (openUpperHalfBall normal base radius) normal (weights index) (weightsNormal index))
    (hpairsMixed : ∀ index, WeakBddPair normal (weightsDirection index) (weightsMixed index))
    (hweightBounds : ∀ index, ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |weights index point| ≤ weightBounds index)
    (hdirectionBounds : ∀ index, ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |weightsDirection index point| ≤ directionBounds index)
    (hnormalBounds : ∀ index, ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |weightsNormal index point| ≤ normalBounds index)
    (hmixedBounds : ∀ index, ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |weightsMixed index point| ≤ mixedBounds index)
    (source : L2D (openUpperHalfBall normal base radius))
    (gradient : Fin dimension → L2D (openUpperHalfBall normal base radius))
    (hessian : Fin dimension → Fin dimension → L2D (openUpperHalfBall normal base radius))
    (hsourceWeight : weights (Sum.inl ()) = fun _ => -1)
    (hgradientWeight : ∀ pair : Fin dimension × Fin dimension,
      weights (Sum.inr (Sum.inl pair)) =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        (fun point => -coefficientDerivative pair.1 pair.2 point))
    (hhessianWeight : ∀ pair : {pair : Fin dimension × Fin dimension // pair ≠ (normal, normal)},
      weights (Sum.inr (Sum.inr pair)) =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        (fun point => -principal pair.val.1 pair.val.2 point))
    (unknownDirection unknownNormal : L2D (openUpperHalfBall normal base radius))
    (hunknownDirection : HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction (hessian normal normal) unknownDirection)
    (hunknownNormal : HasWeakDerivOn (openUpperHalfBall normal base radius)
      normal (hessian normal normal) unknownNormal)
    (termsDirection termsNormal termsMixed :
      NormalRecoveryTerm normal → L2D (openUpperHalfBall normal base radius))
    (htermsDirection : ∀ index, HasWeakDerivOn (openUpperHalfBall normal base radius) direction
      (recoveryTerms normal source gradient hessian index) (termsDirection index))
    (htermsNormal : ∀ index, HasWeakDerivOn (openUpperHalfBall normal base radius) normal
      (recoveryTerms normal source gradient hessian index) (termsNormal index))
    (htermsMixed : ∀ index, HasWeakDerivOn (openUpperHalfBall normal base radius) normal
      (termsDirection index) (termsMixed index))
    (hequation : ∀ᵐ point ∂(volume.restrict (openUpperHalfBall normal base radius)),
      source point + ∑ row, ∑ column,
        (coefficientDerivative row column point * gradient row point +
          principal row column point * hessian column row point) = 0) :
    ∃ recovered : L2D (openUpperHalfBall normal base radius),
      HasWeakDerivOn (openUpperHalfBall normal base radius) normal unknownDirection recovered ∧
      ‖recovered‖ ≤ ellipticity⁻¹ *
        (diagonalMixedBound * ‖hessian normal normal‖ + diagonalFirstBound * ‖unknownNormal‖ +
          ∑ index, (mixedBounds index * ‖recoveryTerms normal source gradient hessian index‖ +
            directionBounds index * ‖termsNormal index‖) +
          ∑ index, (normalBounds index * ‖termsDirection index‖ +
            weightBounds index * ‖termsMixed index‖)) +
        normalBound / ellipticity * ‖unknownDirection‖ := by
  apply exists_second_weak_derivative_of_weighted_identity normal direction base hbase radius hradius
    (principal normal normal) ellipticity normalBound directionBound hellipticity
    hdiagonal hpositive hnormalBound hdirectionBound negativeDiagonalFirst negativeDiagonalMixed
    diagonalFirstBound diagonalMixedBound hdiagonalPair hdiagonalFirst hdiagonalFirstBound
    hdiagonalMixedBound weights weightsDirection weightsNormal weightsMixed
    weightBounds directionBounds normalBounds mixedBounds hpairsDirection hpairsNormal hpairsMixed
    hweightBounds hdirectionBounds hnormalBounds hmixedBounds (hessian normal normal)
    unknownDirection unknownNormal (recoveryTerms normal source gradient hessian)
    termsDirection termsNormal termsMixed hunknownDirection hunknownNormal
    htermsDirection htermsNormal htermsMixed
  exact recovery_identity_of_expanded_equation normal principal coefficientDerivative weights
    source gradient hessian hsourceWeight hgradientWeight hhessianWeight hequation

/-- Each weight is an extension of an upper-side coefficient. Its normal
weak derivatives are unrelated to derivatives of a reflected matrix. -/
structure Coefficients (normal : Fin dimension) (base : CoordinateSpace dimension) (radius : ℝ)
    (principal coefficientDerivative : Fin dimension → Fin dimension → CoordinateSpace dimension → ℝ) where
  ellipticity : ℝ
  ellipticity_pos : 0 < ellipticity
  normalBound : ℝ
  directionBound : Fin dimension → ℝ
  diagonal_contDiff : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
    ContDiffWithinAt ℝ 1 (principal normal normal) (closedUpperHalfSpace normal) point
  diagonal_positive : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
    ellipticity ≤ principal normal normal point
  diagonal_normal_bound : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
    |withinPartial normal normal (principal normal normal) point| ≤ normalBound
  diagonal_direction_bound : ∀ direction,
    ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      |withinPartial normal direction (principal normal normal) point| ≤ directionBound direction
  negativeDiagonalFirst : Fin dimension → CoordinateSpace dimension → ℝ
  negativeDiagonalMixed : Fin dimension → CoordinateSpace dimension → ℝ
  diagonalFirstBound : Fin dimension → ℝ
  diagonalMixedBound : Fin dimension → ℝ
  diagonalPair : ∀ direction,
    WeakBddPair normal (negativeDiagonalFirst direction) (negativeDiagonalMixed direction)
  diagonalFirst_eq : ∀ direction, negativeDiagonalFirst direction
    =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
      (fun point => -partialD direction (principal normal normal) point)
  diagonalFirst_bound : ∀ direction, ∀ᵐ point ∂volume,
    |negativeDiagonalFirst direction point| ≤ diagonalFirstBound direction
  diagonalMixed_bound : ∀ direction, ∀ᵐ point ∂volume,
    |negativeDiagonalMixed direction point| ≤ diagonalMixedBound direction
  weights : NormalRecoveryTerm normal → CoordinateSpace dimension → ℝ
  firstWeights : Fin dimension → NormalRecoveryTerm normal → CoordinateSpace dimension → ℝ
  mixedWeights : Fin dimension → NormalRecoveryTerm normal → CoordinateSpace dimension → ℝ
  weightBounds : NormalRecoveryTerm normal → ℝ
  firstBounds : Fin dimension → NormalRecoveryTerm normal → ℝ
  mixedBounds : Fin dimension → NormalRecoveryTerm normal → ℝ
  weightPair : ∀ direction index, LocalWeakBddPair (openUpperHalfBall normal base radius)
    direction (weights index) (firstWeights direction index)
  firstWeightPair : ∀ direction index,
    WeakBddPair normal (firstWeights direction index) (mixedWeights direction index)
  weights_bound : ∀ index, ∀ᵐ point ∂volume, |weights index point| ≤ weightBounds index
  firstWeights_bound : ∀ direction index, ∀ᵐ point ∂volume,
    |firstWeights direction index point| ≤ firstBounds direction index
  mixedWeights_bound : ∀ direction index, ∀ᵐ point ∂volume,
    |mixedWeights direction index point| ≤ mixedBounds direction index
  sourceWeight_eq : weights (Sum.inl ()) = fun _ => -1
  gradientWeight_eq : ∀ pair : Fin dimension × Fin dimension,
    weights (Sum.inr (Sum.inl pair)) =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
      (fun point => -coefficientDerivative pair.1 pair.2 point)
  hessianWeight_eq : ∀ pair : {pair : Fin dimension × Fin dimension // pair ≠ (normal, normal)},
    weights (Sum.inr (Sum.inr pair)) =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
      (fun point => -principal pair.val.1 pair.val.2 point)

/-- The twice-tangential estimate supplies exactly `hknownFourth`.
All third derivatives are indexed outermost first. The proof constructs
the one-tangential fourth derivatives before the pure normal fourth. -/
theorem exists_pure_normal_fourth_from_twice_tangential
    (normal : Fin dimension) (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (principal coefficientDerivative : Fin dimension → Fin dimension → CoordinateSpace dimension → ℝ)
    (coefficients : Coefficients normal base radius principal coefficientDerivative)
    (source : L2D (openUpperHalfBall normal base radius))
    (sourceFirst : Fin dimension → L2D (openUpperHalfBall normal base radius))
    (sourceSecond : Fin dimension → L2D (openUpperHalfBall normal base radius))
    (gradient : Fin dimension → L2D (openUpperHalfBall normal base radius))
    (hessian : Fin dimension → Fin dimension → L2D (openUpperHalfBall normal base radius))
    (third : Fin dimension → Fin dimension → Fin dimension →
      L2D (openUpperHalfBall normal base radius))
    (hsourceFirst : ∀ direction, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction source (sourceFirst direction))
    (hsourceSecond : ∀ direction, HasWeakDerivOn (openUpperHalfBall normal base radius)
      normal (sourceFirst direction) (sourceSecond direction))
    (hgradient : ∀ direction row, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction (gradient row) (hessian direction row))
    (hhessianSymmetric : ∀ row column, hessian row column = hessian column row)
    (hthird : ∀ direction row column, HasWeakDerivOn (openUpperHalfBall normal base radius)
      direction (hessian row column) (third direction row column))
    (hknownFourth : ∀ direction row column, AtLeastTwoTangential normal direction row column →
      ∃ fourth : L2D (openUpperHalfBall normal base radius),
        HasWeakDerivOn (openUpperHalfBall normal base radius) normal
          (third direction row column) fourth)
    (hequation : ∀ᵐ point ∂(volume.restrict (openUpperHalfBall normal base radius)),
      source point + ∑ row, ∑ column,
        (coefficientDerivative row column point * gradient row point +
          principal row column point * hessian column row point) = 0) :
    (∀ direction, direction ≠ normal →
      ∃ fourth : L2D (openUpperHalfBall normal base radius),
        HasWeakDerivOn (openUpperHalfBall normal base radius) normal
          (third direction normal normal) fourth) ∧
    ∃ fourth : L2D (openUpperHalfBall normal base radius),
      HasWeakDerivOn (openUpperHalfBall normal base radius) normal
        (third normal normal normal) fourth := by
  classical
  let upper := openUpperHalfBall normal base radius
  have hopen : IsOpen upper := isOpen_openUpperHalfBall normal base radius
  obtain ⟨hswapFirst, hswapLast⟩ :=
    third_eq_of_permutation hopen gradient hessian third hgradient hhessianSymmetric hthird
  let firstTerms (direction : Fin dimension) : NormalRecoveryTerm normal → L2D upper :=
    recoveryTerms normal (sourceFirst direction) (hessian direction) (third direction)
  have hfirstTerms (direction : Fin dimension) : ∀ index,
      HasWeakDerivOn upper direction (recoveryTerms normal source gradient hessian index)
        (firstTerms direction index) := by
    intro index
    rcases index with _sourceTerm | pair | pair
    · exact hsourceFirst direction
    · exact hgradient direction pair.1
    · exact hthird direction pair.val.2 pair.val.1
  have hrecovery (direction : Fin dimension)
      (termFourth : {pair : Fin dimension × Fin dimension // pair ≠ (normal, normal)} → L2D upper)
      (htermFourth : ∀ pair, HasWeakDerivOn upper normal
        (third direction pair.val.2 pair.val.1) (termFourth pair)) :
      ∃ fourth : L2D upper, HasWeakDerivOn upper normal (third direction normal normal) fourth := by
    let mixedTerms : NormalRecoveryTerm normal → L2D upper
      | Sum.inl _ => sourceSecond direction
      | Sum.inr (Sum.inl pair) => third normal direction pair.1
      | Sum.inr (Sum.inr pair) => termFourth pair
    have hmixedTerms : ∀ index, HasWeakDerivOn upper normal (firstTerms direction index)
        (mixedTerms index) := by
      intro index
      rcases index with _sourceTerm | pair | pair
      · exact hsourceSecond direction
      · exact hthird normal direction pair.1
      · exact htermFourth pair
    obtain ⟨fourth, hfourth, _⟩ := exists_fourth_derivative_of_expanded_equation
      normal direction base hbase radius hradius principal coefficientDerivative
      coefficients.ellipticity coefficients.normalBound (coefficients.directionBound direction)
      coefficients.ellipticity_pos coefficients.diagonal_contDiff coefficients.diagonal_positive
      coefficients.diagonal_normal_bound (coefficients.diagonal_direction_bound direction)
      (coefficients.negativeDiagonalFirst direction) (coefficients.negativeDiagonalMixed direction)
      (coefficients.diagonalFirstBound direction) (coefficients.diagonalMixedBound direction)
      (coefficients.diagonalPair direction) (coefficients.diagonalFirst_eq direction)
      (coefficients.diagonalFirst_bound direction) (coefficients.diagonalMixed_bound direction)
      coefficients.weights (coefficients.firstWeights direction) (coefficients.firstWeights normal)
      (coefficients.mixedWeights direction) coefficients.weightBounds
      (coefficients.firstBounds direction) (coefficients.firstBounds normal)
      (coefficients.mixedBounds direction) (coefficients.weightPair direction)
      (coefficients.weightPair normal) (coefficients.firstWeightPair direction)
      coefficients.weights_bound (coefficients.firstWeights_bound direction)
      (coefficients.firstWeights_bound normal) (coefficients.mixedWeights_bound direction)
      source gradient hessian coefficients.sourceWeight_eq coefficients.gradientWeight_eq
      coefficients.hessianWeight_eq (third direction normal normal) (third normal normal normal)
      (hthird direction normal normal) (hthird normal normal normal)
      (firstTerms direction) (firstTerms normal) mixedTerms
      (hfirstTerms direction) (hfirstTerms normal) hmixedTerms hequation
    exact ⟨fourth, hfourth⟩
  have htangential (direction : Fin dimension) (hdirection : direction ≠ normal) :
      ∃ fourth : L2D upper, HasWeakDerivOn upper normal (third direction normal normal) fourth := by
    have hexists (pair : {pair : Fin dimension × Fin dimension // pair ≠ (normal, normal)}) :
        ∃ fourth : L2D upper, HasWeakDerivOn upper normal
          (third direction pair.val.2 pair.val.1) fourth := by
      apply hknownFourth direction pair.val.2 pair.val.1
      by_cases hsecond : pair.val.2 = normal
      · have hfirst : pair.val.1 ≠ normal := by
          intro hfirst
          exact pair.property (Prod.ext hfirst hsecond)
        exact Or.inr (Or.inl ⟨hdirection, hfirst⟩)
      · exact Or.inl ⟨hdirection, hsecond⟩
    choose fourth hfourth using hexists
    exact hrecovery direction fourth hfourth
  refine ⟨htangential, ?_⟩
  have hexists (pair : {pair : Fin dimension × Fin dimension // pair ≠ (normal, normal)}) :
      ∃ fourth : L2D upper, HasWeakDerivOn upper normal
        (third normal pair.val.2 pair.val.1) fourth := by
    by_cases hfirst : pair.val.1 = normal
    · have hsecond : pair.val.2 ≠ normal := by
        intro hsecond
        exact pair.property (Prod.ext hfirst hsecond)
      obtain ⟨fourth, hfourth⟩ := htangential pair.val.2 hsecond
      refine ⟨fourth, ?_⟩
      simpa only [hfirst, hswapFirst normal pair.val.2 normal] using hfourth
    · by_cases hsecond : pair.val.2 = normal
      · obtain ⟨fourth, hfourth⟩ := htangential pair.val.1 hfirst
        refine ⟨fourth, ?_⟩
        simpa only [hsecond, hswapLast normal normal pair.val.1,
          hswapFirst normal pair.val.1 normal] using hfourth
      · exact hknownFourth normal pair.val.2 pair.val.1 (Or.inr (Or.inr ⟨hsecond, hfirst⟩))
  choose fourth hfourth using hexists
  exact hrecovery normal fourth hfourth

private theorem withinPartial_contDiffWithinAt_two
    (normal direction : SpatialIndex) {function : SpatialPoint → ℝ}
    {point : SpatialPoint} (hpoint : point ∈ closedUpperHalfSpace normal)
    (hfunction : ContDiffWithinAt ℝ 3 function (closedUpperHalfSpace normal) point) :
    ContDiffWithinAt ℝ 2 (withinPartial normal direction function)
      (closedUpperHalfSpace normal) point := by
  have hderivative : ContDiffWithinAt ℝ 2
      (fderivWithin ℝ function (closedUpperHalfSpace normal))
      (closedUpperHalfSpace normal) point :=
    hfunction.fderivWithin_right (uniqueDiffOn_closedUpperHalfSpace normal)
      (by norm_num) hpoint
  exact hderivative.clm_apply contDiffWithinAt_const

private theorem partialD_projected_eq_withinPartial
    (normal direction : SpatialIndex) (base : SpatialPoint)
    (radius : ℝ) (hradius : 0 ≤ radius) (function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ openUpperHalfBall normal base radius) :
    partialD direction (function ∘ upperHalfBallProjection normal base radius hradius) point =
      withinPartial normal direction function point := by
  have hequal : (function ∘ upperHalfBallProjection normal base radius hradius)
      =ᶠ[𝓝 point] function := by
    filter_upwards [(isOpen_openUpperHalfBall normal base radius).mem_nhds hpoint]
      with other hother
    change function (upperHalfBallProjection normal base radius hradius other) = function other
    rw [upperHalfBallProjection_eq_self normal base radius hradius
      ⟨ball_subset_closedBall hother.1, by
        change 0 ≤ other normal
        exact (show 0 < other normal from hother.2).le⟩]
  have hpartial := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ =>
    derivative (EuclideanSpace.single direction 1)) hequal.fderiv_eq
  rw [withinPartial_eq_partialDerivative normal direction function hpoint.2]
  exact hpartial

/-- One-sided C3 entries supply the local multiplier data used by normal
fourth-derivative recovery. All extension fields and bounds depend only on
the fixed matrix and the fixed half-ball. -/
theorem exists_coefficients_of_oneSided_C3
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius) (principal : TensorField)
    (hregular : ∀ row column, ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 3 (fun other => principal other row column)
        (closedUpperHalfSpace normal) point)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hpositive : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ellipticity ≤ principal point normal normal) :
    Nonempty (Coefficients normal base radius
      (fun row column point => principal point row column)
      (fun row column => withinPartial normal column (fun point => principal point row column))) := by
  classical
  let compact := closedBall base radius ∩ closedUpperHalfSpace normal
  let projection := upperHalfBallProjection normal base radius hradius
  let rawWeight : NormalRecoveryTerm normal → SpatialPoint → ℝ
    | Sum.inl _ => fun _ => -1
    | Sum.inr (Sum.inl pair) => fun point =>
        -withinPartial normal pair.2 (fun other => principal other pair.1 pair.2) point
    | Sum.inr (Sum.inr pair) => fun point => -principal point pair.val.1 pair.val.2
  have hrawWeight (index : NormalRecoveryTerm normal) :
      ∀ point ∈ compact,
        ContDiffWithinAt ℝ 2 (rawWeight index) (closedUpperHalfSpace normal) point := by
    intro point hpoint
    rcases index with _sourceTerm | pair | pair
    · exact contDiffWithinAt_const
    · exact (withinPartial_contDiffWithinAt_two normal pair.2 hpoint.2
        (hregular pair.1 pair.2 point hpoint)).neg
    · exact ((hregular pair.val.1 pair.val.2 point hpoint).of_le (by norm_num)).neg
  have hrawWeightOn (index : NormalRecoveryTerm normal) :
      ContDiffOn ℝ 1 (rawWeight index) compact := by
    intro point hpoint
    exact ((hrawWeight index point hpoint).of_le (by norm_num)).mono inter_subset_right
  have hrawFirstOn (direction : SpatialIndex) (index : NormalRecoveryTerm normal) :
      ContDiffOn ℝ 1 (withinPartial normal direction (rawWeight index)) compact :=
    withinPartial_contDiffOn_halfBall normal direction base radius (hrawWeight index)
  have hweightExtension (index : NormalRecoveryTerm normal) :=
    BoundaryH3.exists_bounds_comp_upperHalfBallProjection normal base hbase radius hradius
      (rawWeight index) (hrawWeightOn index)
  have hfirstExtension (direction : SpatialIndex) (index : NormalRecoveryTerm normal) :=
    BoundaryH3.exists_bounds_comp_upperHalfBallProjection normal base hbase radius hradius
      (withinPartial normal direction (rawWeight index)) (hrawFirstOn direction index)
  choose _weightLipschitz weightBound _hweightNonnegative hweightRegular hweightBounded
    using hweightExtension
  choose firstLipschitz firstBound _hfirstNonnegative hfirstRegular hfirstBounded
    using hfirstExtension
  let weights (index : NormalRecoveryTerm normal) : SpatialPoint → ℝ :=
    rawWeight index ∘ projection
  let firstWeights (direction : SpatialIndex) (index : NormalRecoveryTerm normal) :
      SpatialPoint → ℝ := withinPartial normal direction (rawWeight index) ∘ projection
  let mixedWeights (direction : SpatialIndex) (index : NormalRecoveryTerm normal) :
      SpatialPoint → ℝ := partialD normal (firstWeights direction index)
  have hweightPair (direction : SpatialIndex) (index : NormalRecoveryTerm normal) :
      LocalWeakBddPair (openUpperHalfBall normal base radius) direction
        (weights index) (firstWeights direction index) := by
    apply LocalWeakBddPair.of_lipschitz (hweightRegular index)
      ⟨weightBound index, Eventually.of_forall (hweightBounded index)⟩
      (hfirstRegular direction index).continuous.measurable
    filter_upwards [ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
      with point hpoint
    have hprojection : projection point = point :=
      upperHalfBallProjection_eq_self normal base radius hradius
        ⟨ball_subset_closedBall hpoint.1, by
          change 0 ≤ point normal
          exact (show 0 < point normal from hpoint.2).le⟩
    change partialD direction (rawWeight index ∘ projection) point =
      withinPartial normal direction (rawWeight index) (projection point)
    rw [hprojection]
    exact partialD_projected_eq_withinPartial normal direction base radius hradius
      (rawWeight index) hpoint
  have hfirstPair (direction : SpatialIndex) (index : NormalRecoveryTerm normal) :
      WeakBddPair normal (firstWeights direction index) (mixedWeights direction index) :=
    BoundaryH3.weakBddPair_of_lipschitz normal (hfirstRegular direction index)
      ⟨firstBound direction index, Eventually.of_forall (hfirstBounded direction index)⟩
  have hdiagonal (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 1 (fun other => principal other normal normal)
        (closedUpperHalfSpace normal) point :=
    (hregular normal normal point hpoint).of_le (by norm_num)
  have hdiagonalBound (direction : SpatialIndex) :=
    exists_withinPartial_bound_halfBall normal direction base radius
      (fun point => principal point normal normal) hdiagonal
  choose diagonalBound _hdiagonalNonnegative hdiagonalBounded using hdiagonalBound
  let rawNegativeDiagonal (direction : SpatialIndex) : SpatialPoint → ℝ := fun point =>
    -withinPartial normal direction (fun other => principal other normal normal) point
  have hrawNegativeDiagonal (direction : SpatialIndex) :
      ContDiffOn ℝ 1 (rawNegativeDiagonal direction) compact :=
    (withinPartial_contDiffOn_halfBall normal direction base radius
      (fun point hpoint => (hregular normal normal point hpoint).of_le (by norm_num))).neg
  have hdiagonalExtension (direction : SpatialIndex) :=
    BoundaryH3.exists_bounds_comp_upperHalfBallProjection normal base hbase radius hradius
      (rawNegativeDiagonal direction) (hrawNegativeDiagonal direction)
  choose diagonalLipschitz diagonalFirstBound _hdiagonalFirstNonnegative
    hdiagonalFirstRegular hdiagonalFirstBounded using hdiagonalExtension
  let negativeDiagonalFirst (direction : SpatialIndex) : SpatialPoint → ℝ :=
    rawNegativeDiagonal direction ∘ projection
  refine ⟨{
    ellipticity := ellipticity
    ellipticity_pos := hellipticity
    normalBound := diagonalBound normal
    directionBound := diagonalBound
    diagonal_contDiff := hdiagonal
    diagonal_positive := hpositive
    diagonal_normal_bound := hdiagonalBounded normal
    diagonal_direction_bound := hdiagonalBounded
    negativeDiagonalFirst := negativeDiagonalFirst
    negativeDiagonalMixed := fun direction => partialD normal (negativeDiagonalFirst direction)
    diagonalFirstBound := diagonalFirstBound
    diagonalMixedBound := fun direction => (diagonalLipschitz direction : ℝ)
    diagonalPair := fun direction => BoundaryH3.weakBddPair_of_lipschitz normal
      (hdiagonalFirstRegular direction)
      ⟨diagonalFirstBound direction, Eventually.of_forall (hdiagonalFirstBounded direction)⟩
    diagonalFirst_eq := by
      intro direction
      filter_upwards [ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
        with point hpoint
      have hprojection : projection point = point :=
        upperHalfBallProjection_eq_self normal base radius hradius
          ⟨ball_subset_closedBall hpoint.1, by
            change 0 ≤ point normal
            exact (show 0 < point normal from hpoint.2).le⟩
      change -withinPartial normal direction (fun other => principal other normal normal)
        (projection point) = _
      rw [hprojection, withinPartial_eq_partialDerivative normal direction _ hpoint.2]
      rfl
    diagonalFirst_bound := fun direction => Eventually.of_forall (hdiagonalFirstBounded direction)
    diagonalMixed_bound := fun direction => Eventually.of_forall
      (BoundaryH3.partialD_abs_le_of_lipschitz normal (hdiagonalFirstRegular direction))
    weights := weights
    firstWeights := firstWeights
    mixedWeights := mixedWeights
    weightBounds := weightBound
    firstBounds := firstBound
    mixedBounds := fun direction index => (firstLipschitz direction index : ℝ)
    weightPair := hweightPair
    firstWeightPair := hfirstPair
    weights_bound := fun index => Eventually.of_forall (hweightBounded index)
    firstWeights_bound := fun direction index => Eventually.of_forall (hfirstBounded direction index)
    mixedWeights_bound := fun direction index => Eventually.of_forall
      (BoundaryH3.partialD_abs_le_of_lipschitz normal (hfirstRegular direction index))
    sourceWeight_eq := rfl
    gradientWeight_eq := by
      intro pair
      filter_upwards [ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
        with point hpoint
      have hprojection : projection point = point :=
        upperHalfBallProjection_eq_self normal base radius hradius
          ⟨ball_subset_closedBall hpoint.1, by
            change 0 ≤ point normal
            exact (show 0 < point normal from hpoint.2).le⟩
      change -withinPartial normal pair.2 (fun other => principal other pair.1 pair.2)
        (projection point) = _
      rw [hprojection]
    hessianWeight_eq := by
      intro pair
      filter_upwards [ae_restrict_mem (isOpen_openUpperHalfBall normal base radius).measurableSet]
        with point hpoint
      have hprojection : projection point = point :=
        upperHalfBallProjection_eq_self normal base radius hradius
          ⟨ball_subset_closedBall hpoint.1, by
            change 0 ≤ point normal
            exact (show 0 < point normal from hpoint.2).le⟩
      change -principal (projection point) pair.val.1 pair.val.2 = _
      rw [hprojection]
  }⟩

end JSPPenrose.NormalFourthDerivative.Local
