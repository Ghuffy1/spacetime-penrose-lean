module

public import JSPPenrose.WeakNormalRecovery
public import JSPPenrose.BoundaryThirdDerivatives

/-!
Two weak differentiations of the isolated normal equation on an upper
half-ball. The first derivative of the unknown is already supplied by H3.
The second derivative is constructed by the weak quotient rule from the
other terms of the equation. All coefficient multipliers have explicit
bounded weak derivative pairs. The positive diagonal itself needs only
one-sided C1 regularity on the closed upper half-ball.

For the scalar divergence equation the unknown is u_nn. First use a
tangential direction, with the fourth derivatives containing two tangent
indices as input. Then use the normal direction, with the newly recovered
three-normal-one-tangent derivatives supplying the off-diagonal terms.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Finset MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff

namespace JSPPenrose.NormalFourthDerivative

open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NeumannReflection JSPPenrose.WeakNormalRecovery

variable {dimension : ℕ} {region : Set (CoordinateSpace dimension)}

theorem weakDerivOn_unique_of_isOpen (hregion : IsOpen region)
    (direction : Fin dimension) {function first second : L2D region}
    (hfirst : HasWeakDerivOn region direction function first)
    (hsecond : HasWeakDerivOn region direction function second) : first = second := by
  have hlocal (value : L2D region) : LocallyIntegrableOn value region volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp value).locallyIntegrable (by norm_num))
  apply Lp.ext
  apply EllipticPdes.ae_eq_of_forall_integral_smul_eq
    (Ω := ⟨region, hregion⟩) (hlocal first) (hlocal second)
  intro test htest hsupport hsubset
  have hglobal (value : L2D region) :
      (∫ point, test point * value point) = ∫ point in region, test point * value point :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
      rw [image_eq_zero_of_notMem_tsupport (fun hmem => hpoint (hsubset hmem)), zero_mul])).symm
  have hset : (∫ point in region, first point * test point) =
      ∫ point in region, second point * test point := by
    linarith only [hfirst test htest hsupport hsubset, hsecond test htest hsupport hsubset]
  simp only [smul_eq_mul]
  rw [hglobal first, hglobal second]
  simpa only [mul_comm] using hset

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
    (hpairs : ∀ index, WeakBddPair direction (weights index) (weightDerivatives index))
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
      HasWeakDerivOn region direction (weighted index) (differentiated index) :=
    HasWeakDerivOn.mul_isWkInfty_left direction (hderivatives index)
      (hpairs index).measurable (hpairs index).measurable_deriv (hpairs index).hasWeakPartial
      (hweightBounds index) (hderivativeBounds index)
      (weighted index) (hweighted index) (differentiated index) (hdifferentiated index)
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

abbrev DifferentiatedTerm (I : Type*) := Unit ⊕ (I ⊕ I)

def differentiatedWeights {I : Type*}
    (negativeDiagonalDerivative : CoordinateSpace dimension → ℝ)
    (weights derivatives : I → CoordinateSpace dimension → ℝ) :
    DifferentiatedTerm I → CoordinateSpace dimension → ℝ
  | Sum.inl _ => negativeDiagonalDerivative
  | Sum.inr (Sum.inl index) => derivatives index
  | Sum.inr (Sum.inr index) => weights index

def differentiatedTerms {I : Type*} (unknown : L2D region)
    (terms derivatives : I → L2D region) : DifferentiatedTerm I → L2D region
  | Sum.inl _ => unknown
  | Sum.inr (Sum.inl index) => terms index
  | Sum.inr (Sum.inr index) => derivatives index

def differentiatedBounds {I : Type*} (diagonalBound : ℝ)
    (weightBounds derivativeBounds : I → ℝ) : DifferentiatedTerm I → ℝ
  | Sum.inl _ => diagonalBound
  | Sum.inr (Sum.inl index) => derivativeBounds index
  | Sum.inr (Sum.inr index) => weightBounds index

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
    (hpairsDirection : ∀ index, WeakBddPair direction (weights index) (weightsDirection index))
    (hpairsNormal : ∀ index, WeakBddPair normal (weights index) (weightsNormal index))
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
  have hnextPair : ∀ index, WeakBddPair normal (nextWeights index) (nextDerivatives index) := by
    intro index
    rcases index with unit | index | index
    · exact hdiagonalPair
    · exact hpairsMixed index
    · exact hpairsNormal index
  have hnextBound : ∀ index, ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |nextWeights index point| ≤ nextBounds index := by
    intro index
    rcases index with unit | index | index
    · exact hdiagonalFirstBound
    · exact hdirectionBounds index
    · exact hweightBounds index
  have hnextDerivativeBound : ∀ index, ∀ᵐ point ∂(volume : Measure (CoordinateSpace dimension)),
      |nextDerivatives index point| ≤ nextDerivativeBounds index := by
    intro index
    rcases index with unit | index | index
    · exact hdiagonalMixedBound
    · exact hmixedBounds index
    · exact hnormalBounds index
  have hnextTerms : ∀ index, HasWeakDerivOn (openUpperHalfBall normal base radius)
      normal (nextTerms index) (nextTermDerivatives index) := by
    intro index
    rcases index with unit | index | index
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
    exists_normal_weak_derivative_of_weighted_sum_on_upperHalfBall normal base hbase radius hradius
      diagonal ellipticity normalBound hellipticity hdiagonal hpositive hnormalBound
      nextWeights nextDerivatives nextBounds nextDerivativeBounds
      hnextPair hnextBound hnextDerivativeBound unknownDirection nextTerms nextTermDerivatives
      hnextTerms hnextEquation
  refine ⟨recovered, hweak, ?_⟩
  simpa only [nextBounds, nextDerivativeBounds, nextTerms, nextTermDerivatives,
    differentiatedBounds, differentiatedTerms, Fintype.sum_sum_type, Fintype.sum_unique,
    add_assoc] using hnorm

def recoveryTerms (normal : Fin dimension) (source : L2D region)
    (gradient : Fin dimension → L2D region)
    (hessian : Fin dimension → Fin dimension → L2D region) :
    NormalRecoveryTerm normal → L2D region
  | Sum.inl _ => source
  | Sum.inr (Sum.inl pair) => gradient pair.1
  | Sum.inr (Sum.inr pair) => hessian pair.val.2 pair.val.1

private theorem sum_erase_eq_sum_subtype {I : Type*} [Fintype I] [DecidableEq I]
    (removed : I) (function : I → ℝ) :
    (∑ index ∈ (Finset.univ : Finset I).erase removed, function index) =
      ∑ index : {index : I // index ≠ removed}, function index.val := by
  classical
  let embedding : {index : I // index ≠ removed} ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have hset : (Finset.univ : Finset {index : I // index ≠ removed}).map embedding =
      (Finset.univ : Finset I).erase removed := by
    ext index
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true, embedding, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨entry, rfl⟩
      exact entry.property
    · intro hindex
      exact ⟨⟨index, hindex⟩, rfl⟩
  rw [← hset, Finset.sum_map]
  rfl

theorem recovery_identity_of_expanded_equation
    (normal : Fin dimension)
    (principal coefficientDerivative : Fin dimension → Fin dimension → CoordinateSpace dimension → ℝ)
    (weights : NormalRecoveryTerm normal → CoordinateSpace dimension → ℝ)
    (source : L2D region) (gradient : Fin dimension → L2D region)
    (hessian : Fin dimension → Fin dimension → L2D region)
    (hsourceWeight : weights (Sum.inl ()) = fun _ => -1)
    (hgradientWeight : ∀ pair : Fin dimension × Fin dimension,
      weights (Sum.inr (Sum.inl pair)) =ᵐ[volume.restrict region]
        (fun point => -coefficientDerivative pair.1 pair.2 point))
    (hhessianWeight : ∀ pair : {pair : Fin dimension × Fin dimension // pair ≠ (normal, normal)},
      weights (Sum.inr (Sum.inr pair)) =ᵐ[volume.restrict region]
        (fun point => -principal pair.val.1 pair.val.2 point))
    (hequation : ∀ᵐ point ∂(volume.restrict region), source point + ∑ row, ∑ column,
      (coefficientDerivative row column point * gradient row point +
        principal row column point * hessian column row point) = 0) :
    (fun point => principal normal normal point * hessian normal normal point)
      =ᵐ[volume.restrict region]
        (fun point => ∑ index, weights index point *
          recoveryTerms normal source gradient hessian index point) := by
  classical
  filter_upwards [hequation, Filter.eventually_all.mpr hgradientWeight,
    Filter.eventually_all.mpr hhessianWeight] with point hpoint hgradientAt hhessianAt
  have hisolate := isolate_normal_hessian_identity normal
    (fun row column => principal row column point)
    (fun row column => coefficientDerivative row column point)
    (source point) (fun row => gradient row point) (fun column row => hessian column row point) hpoint
  have hsum : (∑ index, weights index point * recoveryTerms normal source gradient hessian index point) =
      -source point - (∑ row, ∑ column, coefficientDerivative row column point * gradient row point) -
        ∑ pair ∈ (Finset.univ : Finset (Fin dimension × Fin dimension)).erase (normal, normal),
          principal pair.1 pair.2 point * hessian pair.2 pair.1 point := by
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, recoveryTerms,
      hsourceWeight, hgradientAt, hhessianAt, neg_mul]
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, Fintype.sum_prod_type]
    rw [← sum_erase_eq_sum_subtype (normal, normal)
      (fun pair : Fin dimension × Fin dimension =>
        principal pair.1 pair.2 point * hessian pair.2 pair.1 point)]
    ring
  exact hisolate.trans hsum.symm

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
    (hpairsDirection : ∀ index, WeakBddPair direction (weights index) (weightsDirection index))
    (hpairsNormal : ∀ index, WeakBddPair normal (weights index) (weightsNormal index))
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

theorem weakDerivOn_commute (first second : Fin dimension)
    {function firstDerivative secondDerivative third : L2D region}
    (hfirst : HasWeakDerivOn region first function firstDerivative)
    (hsecond : HasWeakDerivOn region second function secondDerivative)
    (hthird : HasWeakDerivOn region second firstDerivative third) :
    HasWeakDerivOn region first secondDerivative third := by
  intro test htest hsupport hsubset
  obtain ⟨hfirstTest, hfirstSupport, hfirstSubset⟩ := isTest_partialD htest hsupport hsubset first
  obtain ⟨hsecondTest, hsecondSupport, hsecondSubset⟩ := isTest_partialD htest hsupport hsubset second
  have h1 := hsecond (partialD first test) hfirstTest hfirstSupport hfirstSubset
  have h2 := hfirst (partialD second test) hsecondTest hsecondSupport hsecondSubset
  have h3 := hthird test htest hsupport hsubset
  rw [partialD_partialD_swap htest first second] at h1
  linarith only [h1, h2, h3]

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
  weightPair : ∀ direction index, WeakBddPair direction (weights index) (firstWeights direction index)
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

def AtLeastTwoTangential (normal first second third : Fin dimension) : Prop :=
  (first ≠ normal ∧ second ≠ normal) ∨
    (first ≠ normal ∧ third ≠ normal) ∨ (second ≠ normal ∧ third ≠ normal)

theorem third_eq_of_permutation
    (hregion : IsOpen region)
    (gradient : Fin dimension → L2D region)
    (hessian : Fin dimension → Fin dimension → L2D region)
    (third : Fin dimension → Fin dimension → Fin dimension → L2D region)
    (hgradient : ∀ direction row, HasWeakDerivOn region direction (gradient row) (hessian direction row))
    (hhessianSymmetric : ∀ row column, hessian row column = hessian column row)
    (hthird : ∀ direction row column,
      HasWeakDerivOn region direction (hessian row column) (third direction row column)) :
    (∀ first second last, third first second last = third second first last) ∧
      ∀ first second last, third first second last = third first last second := by
  constructor
  · intro first second last
    exact weakDerivOn_unique_of_isOpen hregion first (hthird first second last)
      (weakDerivOn_commute first second (hgradient first last) (hgradient second last)
        (hthird second first last))
  · intro first second last
    apply weakDerivOn_unique_of_isOpen hregion first (hthird first second last)
    simpa only [hhessianSymmetric last second] using hthird first last second

/-- The H2 estimate for D_t D_s u gives the derivative of D_j D_s D_t u.
Taking j equal to the normal and permuting the other third derivatives
provides the input shape used in normal recovery. -/
theorem known_fourth_of_twice_tangential_H2
    (normal : Fin dimension) (hregion : IsOpen region)
    (gradient : Fin dimension → L2D region)
    (hessian : Fin dimension → Fin dimension → L2D region)
    (third : Fin dimension → Fin dimension → Fin dimension → L2D region)
    (hgradient : ∀ direction row, HasWeakDerivOn region direction (gradient row) (hessian direction row))
    (hhessianSymmetric : ∀ row column, hessian row column = hessian column row)
    (hthird : ∀ direction row column,
      HasWeakDerivOn region direction (hessian row column) (third direction row column))
    (hknown : ∀ first second, first ≠ normal → second ≠ normal → ∀ last,
      ∃ fourth : L2D region, HasWeakDerivOn region last (third normal first second) fourth) :
    ∀ direction row column, AtLeastTwoTangential normal direction row column →
      ∃ fourth : L2D region, HasWeakDerivOn region normal (third direction row column) fourth := by
  obtain ⟨hswapFirst, hswapLast⟩ :=
    third_eq_of_permutation hregion gradient hessian third hgradient hhessianSymmetric hthird
  intro direction row column htangential
  have hpermute (first second last : Fin dimension) :
      third first second last = third last first second := by
    rw [hswapLast first second last, hswapFirst first last second]
  rcases htangential with hpair | hpair | hpair
  · obtain ⟨fourth, hfourth⟩ := hknown direction row hpair.1 hpair.2 column
    refine ⟨fourth, ?_⟩
    rw [hpermute direction row column]
    exact weakDerivOn_commute normal column (hthird normal direction row)
      (hthird column direction row) hfourth
  · obtain ⟨fourth, hfourth⟩ := hknown direction column hpair.1 hpair.2 row
    refine ⟨fourth, ?_⟩
    rw [hswapFirst direction row column]
    exact weakDerivOn_commute normal row (hthird normal direction column)
      (hthird row direction column) hfourth
  · obtain ⟨fourth, hfourth⟩ := hknown row column hpair.1 hpair.2 direction
    exact ⟨fourth, weakDerivOn_commute normal direction (hthird normal row column)
      (hthird direction row column) hfourth⟩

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
    rcases index with unit | pair | pair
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
      rcases index with unit | pair | pair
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

end JSPPenrose.NormalFourthDerivative
