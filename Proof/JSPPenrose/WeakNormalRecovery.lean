module

public import EllipticPdes.Regularity.DifferentiatedWkInfty
public import EllipticPdes.Regularity.Boundary.WeakQuotientRule
public import JSPPenrose.HalfSpaceWeakQuotient

/-!
Weak normal recovery from a finite weighted right-hand side. In the scalar
divergence equation, the right-hand side is the source, first derivatives
weighted by coefficient derivatives, and all Hessian entries except the
pure normal entry. No third classical derivative is assumed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff

namespace JSPPenrose.WeakNormalRecovery

open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

variable {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}

/-- The source, coefficient-gradient terms and all non-normal Hessian
terms of the expanded scalar divergence equation. -/
abbrev NormalRecoveryTerm (normal : Fin dimension) :=
  Unit ⊕ ((Fin dimension × Fin dimension) ⊕
    {pair : Fin dimension × Fin dimension // pair ≠ (normal, normal)})

theorem isolate_normal_hessian_identity
    (normal : Fin dimension) (principal coefficientDerivative : Fin dimension → Fin dimension → ℝ)
    (source : ℝ) (gradient : Fin dimension → ℝ) (hessian : Fin dimension → Fin dimension → ℝ)
    (hequation : source + ∑ row, ∑ column,
      (coefficientDerivative row column * gradient row + principal row column * hessian column row) = 0) :
    principal normal normal * hessian normal normal =
      -source - (∑ row, ∑ column, coefficientDerivative row column * gradient row) -
        ∑ pair ∈ (Finset.univ : Finset (Fin dimension × Fin dimension)).erase (normal, normal),
          principal pair.1 pair.2 * hessian pair.2 pair.1 := by
  let principalTerm : Fin dimension × Fin dimension → ℝ := fun pair =>
    principal pair.1 pair.2 * hessian pair.2 pair.1
  have hpairSum : (∑ row, ∑ column, principal row column * hessian column row) =
      ∑ pair : Fin dimension × Fin dimension, principalTerm pair := by
    symm
    simpa only [principalTerm] using Fintype.sum_prod_type principalTerm
  have hsplit : (∑ row, ∑ column, principal row column * hessian column row) =
      (∑ pair ∈ (Finset.univ : Finset (Fin dimension × Fin dimension)).erase (normal, normal),
        principal pair.1 pair.2 * hessian pair.2 pair.1) +
        principal normal normal * hessian normal normal := by
    rw [hpairSum]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ (normal, normal))).symm
  simp only [Finset.sum_add_distrib] at hequation
  rw [hsplit] at hequation
  linarith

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

private theorem integral_lp_finsetSum_mul {I : Type*} [Fintype I]
    (terms : I → L2D region) {test : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (htest : ContDiff ℝ (⊤ : ℕ∞) test) (hsupport : HasCompactSupport test) :
    (∫ point in region, (∑ index, terms index) point * test point) =
      ∑ index, ∫ point in region, terms index point * test point := by
  have hfunction : (fun point => (∑ index, terms index) point * test point) =ᵐ[volume.restrict region]
      fun point => ∑ index, terms index point * test point := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ terms] with point hpoint
    rw [hpoint, Finset.sum_mul]
  rw [integral_congr_ae hfunction]
  exact integral_finsetSum _ (fun index _ => integrable_mul_testFn (terms index) htest hsupport)

private theorem weakDerivOn_finsetSum {I : Type*} [Fintype I]
    (normal : Fin dimension) (terms derivatives : I → L2D region)
    (hderivative : ∀ index, HasWeakDerivOn region normal (terms index) (derivatives index)) :
    HasWeakDerivOn region normal (∑ index, terms index) (∑ index, derivatives index) := by
  intro test htest hsupport hsubset
  rw [integral_lp_finsetSum_mul terms (contDiff_partialD htest normal)
    (hasCompactSupport_partialD hsupport normal), integral_lp_finsetSum_mul derivatives htest hsupport]
  simp_rw [hderivative _ test htest hsupport hsubset]
  simp only [Finset.sum_neg_distrib]

private theorem exists_weighted_sum_weak_derivative
    {I : Type*} [Fintype I] (normal : Fin dimension)
    (weights weightDerivatives : I → EuclideanSpace ℝ (Fin dimension) → ℝ)
    (weightBounds derivativeBounds : I → ℝ)
    (hpairs : ∀ index, WeakBddPair normal (weights index) (weightDerivatives index))
    (hweightBounds : ∀ index, ∀ᵐ point ∂(volume : Measure (EuclideanSpace ℝ (Fin dimension))),
      |weights index point| ≤ weightBounds index)
    (hderivativeBounds : ∀ index, ∀ᵐ point ∂(volume : Measure (EuclideanSpace ℝ (Fin dimension))),
      |weightDerivatives index point| ≤ derivativeBounds index)
    (terms derivatives : I → L2D region)
    (hderivatives : ∀ index, HasWeakDerivOn region normal (terms index) (derivatives index)) :
    ∃ weighted weightedDerivative : L2D region,
      weighted =ᵐ[volume.restrict region]
        (fun point => ∑ index, weights index point * terms index point) ∧
      weightedDerivative =ᵐ[volume.restrict region]
        (fun point => ∑ index : I, (weightDerivatives index point * terms index point +
          weights index point * derivatives index point)) ∧
      HasWeakDerivOn region normal weighted weightedDerivative ∧
      ‖weightedDerivative‖ ≤
        ∑ index : I, (derivativeBounds index * ‖terms index‖ + weightBounds index * ‖derivatives index‖) := by
  classical
  let weighted : I → L2D region := fun index =>
    mulCoeffL (hpairs index).measurable (ae_restrict_of_ae (hweightBounds index)) (terms index)
  let differentiated : I → L2D region := fun index =>
    mulCoeffL (hpairs index).measurable_deriv (ae_restrict_of_ae (hderivativeBounds index)) (terms index) +
      mulCoeffL (hpairs index).measurable (ae_restrict_of_ae (hweightBounds index)) (derivatives index)
  have hweighted (index : I) : weighted index =ᵐ[volume.restrict region]
      fun point => weights index point * terms index point :=
    mulCoeffL_coeFn _ _ _
  have hdifferentiated (index : I) : differentiated index =ᵐ[volume.restrict region]
      fun point => weightDerivatives index point * terms index point +
        weights index point * derivatives index point :=
    mulCoeffL_add_coeFn _ _ _ _ _ _
  have hweightedDerivative (index : I) :
      HasWeakDerivOn region normal (weighted index) (differentiated index) :=
    HasWeakDerivOn.mul_isWkInfty_left normal (hderivatives index)
      (hpairs index).measurable (hpairs index).measurable_deriv (hpairs index).hasWeakPartial
      (hweightBounds index) (hderivativeBounds index)
      (weighted index) (hweighted index) (differentiated index) (hdifferentiated index)
  let total : L2D region := ∑ index, weighted index
  let totalDerivative : L2D region := ∑ index, differentiated index
  have htotal : total =ᵐ[volume.restrict region]
      fun point => ∑ index, weights index point * terms index point := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ weighted,
      Filter.eventually_all.mpr hweighted] with point hsum hpoint
    rw [hsum]
    exact Finset.sum_congr rfl fun index _ => hpoint index
  have htotalDerivative : totalDerivative =ᵐ[volume.restrict region]
      fun point => ∑ index : I, (weightDerivatives index point * terms index point +
        weights index point * derivatives index point) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ differentiated,
      Filter.eventually_all.mpr hdifferentiated] with point hsum hpoint
    rw [hsum]
    exact Finset.sum_congr rfl fun index _ => hpoint index
  have htotalWeak : HasWeakDerivOn region normal total totalDerivative :=
    weakDerivOn_finsetSum normal weighted differentiated hweightedDerivative
  refine ⟨total, totalDerivative, htotal, htotalDerivative, htotalWeak, ?_⟩
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro index _
  exact (norm_add_le _ _).trans (add_le_add
    (norm_mulCoeffL_le (hpairs index).measurable_deriv
      (ae_restrict_of_ae (hderivativeBounds index)) (terms index))
    (norm_mulCoeffL_le (hpairs index).measurable
      (ae_restrict_of_ae (hweightBounds index)) (derivatives index)))

/-- Recover a normal weak derivative from a finite weighted identity when
the diagonal coefficient has a global positive C1 representative. -/
theorem exists_normal_weak_derivative_of_weighted_sum
    {I : Type*} [Fintype I] (hregion : MeasurableSet region) (normal : Fin dimension)
    (coefficient : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hcoefficient : ContDiff ℝ 1 coefficient)
    (ellipticity normalBound : ℝ) (hellipticity : 0 < ellipticity)
    (hpositive : ∀ᵐ point ∂(volume : Measure (EuclideanSpace ℝ (Fin dimension))),
      ellipticity ≤ coefficient point)
    (hnormalBound : ∀ᵐ point ∂(volume : Measure (EuclideanSpace ℝ (Fin dimension))),
      |partialD normal coefficient point| ≤ normalBound)
    (weights weightDerivatives : I → EuclideanSpace ℝ (Fin dimension) → ℝ)
    (weightBounds derivativeBounds : I → ℝ)
    (hpairs : ∀ index, WeakBddPair normal (weights index) (weightDerivatives index))
    (hweightBounds : ∀ index, ∀ᵐ point ∂(volume : Measure (EuclideanSpace ℝ (Fin dimension))),
      |weights index point| ≤ weightBounds index)
    (hderivativeBounds : ∀ index, ∀ᵐ point ∂(volume : Measure (EuclideanSpace ℝ (Fin dimension))),
      |weightDerivatives index point| ≤ derivativeBounds index)
    (unknown : L2D region) (terms derivatives : I → L2D region)
    (hderivatives : ∀ index, HasWeakDerivOn region normal (terms index) (derivatives index))
    (hequation : (fun point => coefficient point * unknown point) =ᵐ[volume.restrict region]
      fun point => ∑ index, weights index point * terms index point) :
    ∃ recovered : L2D region,
      HasWeakDerivOn region normal unknown recovered ∧
      recovered =ᵐ[volume.restrict region] (fun point =>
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
    exists_hasWeakDerivOn_of_mul_contDiff_left hregion normal hcoefficient hellipticity hpositive
      hnormalBound (hweighted.trans hequation.symm) hweak
  refine ⟨recovered, hrecovered, hrepresentation.trans ?_, ?_⟩
  · filter_upwards [hweightedDerivative] with point hpoint
    rw [hpoint]
  · exact hnormRecovered.trans (add_le_add
      (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hellipticity.le)) le_rfl)

/-- Local upper-side C1 regularity and positivity of the diagonal coefficient
suffice for the same weighted-sum recovery on an open upper half-ball. -/
theorem exists_normal_weak_derivative_of_weighted_sum_on_upperHalfBall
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
    (hpairs : ∀ index, WeakBddPair normal (weights index) (weightDerivatives index))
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

/-- The expanded divergence equation supplies the weighted-sum identity.
Only normal derivatives of the source, gradient, and non-normal Hessian
entries are inputs. The recovered derivative is the pure normal third one. -/
theorem exists_pure_normal_third_derivative_of_expanded_equation_on_upperHalfBall
    (normal : Fin dimension)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (principal coefficientDerivative :
      Fin dimension → Fin dimension → EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hprincipalNormal : ∀ point ∈ Metric.closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 (principal normal normal) (closedUpperHalfSpace normal) point)
    (ellipticity normalBound : ℝ) (hellipticity : 0 < ellipticity)
    (hpositive : ∀ point ∈ Metric.closedBall base radius ∩ closedUpperHalfSpace normal,
      ellipticity ≤ principal normal normal point)
    (hnormalBound : ∀ point ∈ Metric.closedBall base radius ∩ closedUpperHalfSpace normal,
      |withinPartial normal normal (principal normal normal) point| ≤ normalBound)
    (source : L2D (openUpperHalfBall normal base radius)) (gradient : Fin dimension → L2D (openUpperHalfBall normal base radius))
    (hessian : Fin dimension → Fin dimension → L2D (openUpperHalfBall normal base radius))
    (weights weightDerivatives : NormalRecoveryTerm normal → EuclideanSpace ℝ (Fin dimension) → ℝ)
    (weightBounds derivativeBounds : NormalRecoveryTerm normal → ℝ)
    (hpairs : ∀ index, WeakBddPair normal (weights index) (weightDerivatives index))
    (hweightBounds : ∀ index, ∀ᵐ point ∂(volume : Measure (EuclideanSpace ℝ (Fin dimension))),
      |weights index point| ≤ weightBounds index)
    (hderivativeBounds : ∀ index, ∀ᵐ point ∂(volume : Measure (EuclideanSpace ℝ (Fin dimension))),
      |weightDerivatives index point| ≤ derivativeBounds index)
    (hsourceWeight : weights (Sum.inl ()) = fun _ => -1)
    (hgradientWeight : ∀ pair : Fin dimension × Fin dimension,
      weights (Sum.inr (Sum.inl pair)) =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        (fun point => -coefficientDerivative pair.1 pair.2 point))
    (hhessianWeight : ∀ pair : {pair : Fin dimension × Fin dimension // pair ≠ (normal, normal)},
      weights (Sum.inr (Sum.inr pair)) =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        (fun point => -principal pair.val.1 pair.val.2 point))
    (normalDerivatives : NormalRecoveryTerm normal → L2D (openUpperHalfBall normal base radius))
    (hsourceDerivative : HasWeakDerivOn (openUpperHalfBall normal base radius) normal source (normalDerivatives (Sum.inl ())))
    (hgradientDerivatives : ∀ pair : Fin dimension × Fin dimension,
      HasWeakDerivOn (openUpperHalfBall normal base radius) normal (gradient pair.1) (normalDerivatives (Sum.inr (Sum.inl pair))))
    (hhessianDerivatives : ∀ pair : {pair : Fin dimension × Fin dimension // pair ≠ (normal, normal)},
      HasWeakDerivOn (openUpperHalfBall normal base radius) normal (hessian pair.val.2 pair.val.1)
        (normalDerivatives (Sum.inr (Sum.inr pair))))
    (hequation : ∀ᵐ point ∂(volume.restrict (openUpperHalfBall normal base radius)), source point + ∑ row, ∑ column,
      (coefficientDerivative row column point * gradient row point +
        principal row column point * hessian column row point) = 0) :
    ∃ recovered : L2D (openUpperHalfBall normal base radius),
      HasWeakDerivOn (openUpperHalfBall normal base radius) normal (hessian normal normal) recovered ∧
      recovered =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] (fun point =>
        ((∑ index : NormalRecoveryTerm normal, (weightDerivatives index point *
          (match index with
            | Sum.inl _ => source
            | Sum.inr (Sum.inl pair) => gradient pair.1
            | Sum.inr (Sum.inr pair) => hessian pair.val.2 pair.val.1) point +
            weights index point * normalDerivatives index point)) -
          partialD normal (principal normal normal) point * hessian normal normal point) /
            principal normal normal point) ∧
      ‖recovered‖ ≤ ellipticity⁻¹ *
        (∑ index : NormalRecoveryTerm normal, (derivativeBounds index *
          ‖(match index with
            | Sum.inl _ => source
            | Sum.inr (Sum.inl pair) => gradient pair.1
            | Sum.inr (Sum.inr pair) => hessian pair.val.2 pair.val.1)‖ +
          weightBounds index * ‖normalDerivatives index‖)) +
            normalBound / ellipticity * ‖hessian normal normal‖ := by
  classical
  let terms : NormalRecoveryTerm normal → L2D (openUpperHalfBall normal base radius)
    | Sum.inl _ => source
    | Sum.inr (Sum.inl pair) => gradient pair.1
    | Sum.inr (Sum.inr pair) => hessian pair.val.2 pair.val.1
  have htermDerivatives : ∀ index, HasWeakDerivOn (openUpperHalfBall normal base radius) normal (terms index) (normalDerivatives index) := by
    intro index
    rcases index with sourceIndex | pair | pair
    · cases sourceIndex
      exact hsourceDerivative
    · exact hgradientDerivatives pair
    · exact hhessianDerivatives pair
  have hweighted : (fun point => principal normal normal point * hessian normal normal point) =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
      fun point => ∑ index, weights index point * terms index point := by
    filter_upwards [hequation, Filter.eventually_all.mpr hgradientWeight,
      Filter.eventually_all.mpr hhessianWeight] with point hpoint hgradientAt hhessianAt
    have hisolate := isolate_normal_hessian_identity normal
      (fun row column => principal row column point)
      (fun row column => coefficientDerivative row column point)
      (source point) (fun row => gradient row point) (fun column row => hessian column row point) hpoint
    have hsum : (∑ index, weights index point * terms index point) =
        -source point - (∑ row, ∑ column, coefficientDerivative row column point * gradient row point) -
          ∑ pair ∈ (Finset.univ : Finset (Fin dimension × Fin dimension)).erase (normal, normal),
            principal pair.1 pair.2 point * hessian pair.2 pair.1 point := by
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, terms,
        hsourceWeight, hgradientAt, hhessianAt, neg_mul]
      rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
      rw [Fintype.sum_prod_type]
      rw [← sum_erase_eq_sum_subtype (normal, normal)
        (fun pair : Fin dimension × Fin dimension =>
          principal pair.1 pair.2 point * hessian pair.2 pair.1 point)]
      ring
    exact hisolate.trans hsum.symm
  obtain ⟨recovered, hweak, hrepresentation, hnorm⟩ :=
    exists_normal_weak_derivative_of_weighted_sum_on_upperHalfBall normal base hbase radius hradius
      (principal normal normal) ellipticity normalBound hellipticity hprincipalNormal hpositive
      hnormalBound weights weightDerivatives weightBounds derivativeBounds hpairs hweightBounds hderivativeBounds
      (hessian normal normal) terms normalDerivatives htermDerivatives hweighted
  exact ⟨recovered, hweak, hrepresentation, hnorm⟩

/-- Combine the recovered normal derivative with the already available
tangential derivatives of the pure normal Hessian entry. -/
theorem hasWeakGradOn_of_normal_and_tangential
    (normal : Fin dimension) (function normalDerivative : L2D region)
    (tangentialDerivative : Fin dimension → L2D region)
    (hnormal : HasWeakDerivOn region normal function normalDerivative)
    (htangential : ∀ index, index ≠ normal →
      HasWeakDerivOn region index function (tangentialDerivative index)) :
    EllipticPdes.Embedding.HasWeakGradOn region function
      (fun index => if index = normal then (normalDerivative : EuclideanSpace ℝ (Fin dimension) → ℝ)
        else (tangentialDerivative index : EuclideanSpace ℝ (Fin dimension) → ℝ)) := by
  intro test htest hsupport hsubset index
  by_cases hindex : index = normal
  · subst index
    simpa only [ite_eq_left rfl, ite_true] using hnormal test htest hsupport hsubset
  · simpa only [ite_eq_right hindex] using htangential index hindex test htest hsupport hsubset

end JSPPenrose.WeakNormalRecovery
