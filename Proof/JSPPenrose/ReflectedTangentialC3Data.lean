module

public import JSPPenrose.TangentialSignedWeakPair

/-!
One-sided C3 coefficients supply the multipliers for two tangential
differentiations of the reflected equation. The first tangential field
has a global Lipschitz extension. Each of its first derivatives is
replaced, locally, by a separately extended upper-side second jet.
Those second jets have bounded tangential weak derivatives.

The replacement is needed because differentiating the first extension
globally also differentiates its metric projection outside the patch.
The equation and all multiplier products only use agreement on the
inner ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal

namespace JSPPenrose.NeumannReflection

open EllipticPdes.Sobolev EllipticPdes.Regularity

variable {dimension : ℕ}

private theorem first_withinPartial_contDiffWithinAt_two
    (normal direction : Fin dimension) {function : CoordinateSpace dimension → ℝ}
    {point : CoordinateSpace dimension} (hpoint : point ∈ closedUpperHalfSpace normal)
    (hfunction : ContDiffWithinAt ℝ 3 function (closedUpperHalfSpace normal) point) :
    ContDiffWithinAt ℝ 2 (withinPartial normal direction function)
      (closedUpperHalfSpace normal) point := by
  exact (hfunction.fderivWithin_right (uniqueDiffOn_closedUpperHalfSpace normal)
    (by norm_num) hpoint).clm_apply contDiffWithinAt_const

private theorem projected_jet_signedExtension_eq
    (normal : Fin dimension) (sign : ℝ)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius)
    (function : CoordinateSpace dimension → ℝ)
    {point : CoordinateSpace dimension} (hpoint : point ∈ closedBall base radius) :
    signedExtension normal sign
        (function ∘ upperHalfBallProjection normal base radius hradius) point =
      signedExtension normal sign function point := by
  by_cases hpositive : 0 ≤ point normal
  · rw [signedExtension_of_nonneg normal sign _ hpositive,
      signedExtension_of_nonneg normal sign _ hpositive]
    change function (upperHalfBallProjection normal base radius hradius point) = function point
    rw [upperHalfBallProjection_eq_self normal base radius hradius ⟨hpoint, hpositive⟩]
  · have hnegative : point normal < 0 := lt_of_not_ge hpositive
    have hreflected : reflection normal point ∈ closedBall base radius := by
      simpa only [mem_closedBall, reflection_dist_center normal base hbase] using hpoint
    have hreflectedPositive : 0 ≤ reflection normal point normal := by
      rw [reflection_apply_normal]
      linarith
    rw [signedExtension_of_neg normal sign _ hnegative,
      signedExtension_of_neg normal sign _ hnegative]
    change sign * function (upperHalfBallProjection normal base radius hradius
      (reflection normal point)) = sign * function (reflection normal point)
    rw [upperHalfBallProjection_eq_self normal base radius hradius
      ⟨hreflected, hreflectedPositive⟩]

/-- Fix one tangential derivative of a scalar matrix entry. Its divergence
coefficients can be chosen with all further tangential weak derivatives,
using C3 regularity only on the closed upper half-ball. -/
theorem exists_second_tangential_multiplier_data
    (normal tangent : Fin dimension) (htangent : tangent ≠ normal)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (radius outerRadius : ℝ) (hradius : 0 ≤ radius) (houter : radius < outerRadius)
    (sign : ℝ) (hsign : sign = 1 ∨ sign = -1)
    (function : CoordinateSpace dimension → ℝ)
    (hfunction : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 3 function (closedUpperHalfSpace normal) point)
    (htrace : sign = -1 → ∀ point ∈ ball base outerRadius,
      point normal = 0 → function point = 0) :
    ∃ first : CoordinateSpace dimension → ℝ,
      ∃ firstConstant : ℝ≥0, ∃ firstBound secondBound thirdBound : ℝ,
        ∃ second : Fin dimension → CoordinateSpace dimension → ℝ,
          ∃ third : Fin dimension → Fin dimension → CoordinateSpace dimension → ℝ,
            0 ≤ firstBound ∧ 0 ≤ secondBound ∧ 0 ≤ thirdBound ∧
            LipschitzWith firstConstant first ∧
            (∀ point, |first point| ≤ firstBound) ∧
            (∀ point ∈ closedBall base radius,
              first point = signedExtension normal sign (withinPartial normal tangent function) point) ∧
            (∀ direction, WeakBddPair direction first (partialD direction first)) ∧
            (∀ direction, partialD direction first =ᵐ[volume.restrict (ball base radius)]
              second direction) ∧
            (∀ direction, ∀ point, |second direction point| ≤ secondBound) ∧
            (∀ next direction, next ≠ normal →
              WeakBddPair next (second direction) (third next direction)) ∧
            (∀ next direction, ∀ point, |third next direction point| ≤ thirdBound) := by
  classical
  let compact := closedBall base radius ∩ closedUpperHalfSpace normal
  let firstJet := withinPartial normal tangent function
  let secondJet (direction : Fin dimension) := withinPartial normal direction firstJet
  let projection := upperHalfBallProjection normal base radius hradius
  have hfirstJet (point : CoordinateSpace dimension) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 2 firstJet (closedUpperHalfSpace normal) point :=
    first_withinPartial_contDiffWithinAt_two normal tangent hpoint.2 (hfunction point hpoint)
  have hsecondJet (direction : Fin dimension) : ContDiffOn ℝ 1 (secondJet direction) compact :=
    withinPartial_contDiffOn_halfBall normal direction base radius hfirstJet
  obtain ⟨first, firstConstant, rawFirstBound, hfirst, hfirstBound, hfirstAgree⟩ :=
    exists_bounded_lipschitz_signed_withinPartial normal tangent htangent base hbase
      radius outerRadius hradius houter sign hsign function
      (fun point hpoint => (hfunction point hpoint).of_le (by norm_num)) htrace
  have hjetExtension (direction : Fin dimension) :=
    BoundaryH3.exists_bounds_comp_upperHalfBallProjection normal base hbase radius hradius
      (secondJet direction) (hsecondJet direction)
  choose secondConstant rawSecondBound hsecondBoundNonnegative hsecondLip hsecondBound
    using hjetExtension
  let second (direction : Fin dimension) : CoordinateSpace dimension → ℝ :=
    signedExtension normal (sign * reflectionSign normal direction) (secondJet direction ∘ projection)
  let third (next direction : Fin dimension) : CoordinateSpace dimension → ℝ :=
    signedExtension normal (sign * reflectionSign normal direction)
      (partialD next (secondJet direction ∘ projection))
  have hsignAbs (direction : Fin dimension) : |sign * reflectionSign normal direction| = 1 := by
    rw [abs_mul, abs_reflectionSign]
    rcases hsign with rfl | rfl <;> norm_num
  have hsecondAll (direction : Fin dimension) (point : CoordinateSpace dimension) :
      |second direction point| ≤ rawSecondBound direction := by
    have h := signedExtension_abs_le normal (sign * reflectionSign normal direction)
      (hsecondBound direction) point
    change |signedExtension normal (sign * reflectionSign normal direction)
      (fun other => secondJet direction (projection other)) point| ≤ rawSecondBound direction
    simpa only [hsignAbs, max_self, one_mul] using h
  have hthirdAll (next direction : Fin dimension) (point : CoordinateSpace dimension) :
      |third next direction point| ≤ (secondConstant direction : ℝ) := by
    have h := signedExtension_abs_le normal (sign * reflectionSign normal direction)
      (BoundaryH3.partialD_abs_le_of_lipschitz next (hsecondLip direction)) point
    simpa only [third, hsignAbs, max_self, one_mul] using h
  have hpair (next direction : Fin dimension) (hnext : next ≠ normal) :
      WeakBddPair next (second direction) (third next direction) :=
    weakBddPair_signedExtension_tangent normal next hnext
      (sign * reflectionSign normal direction) (hsecondLip direction) (hsecondBound direction)
  have hfirstDerivative (direction : Fin dimension) :
      partialD direction first =ᵐ[volume.restrict (ball base radius)] second direction := by
    have hnonzero : ∀ᵐ point : CoordinateSpace dimension ∂volume, point normal ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not] using volume_interface normal
    filter_upwards [ae_restrict_of_ae hnonzero,
      ae_restrict_mem isOpen_ball.measurableSet] with point hnonzero hpoint
    have hgerm : first =ᶠ[𝓝 point] signedExtension normal sign firstJet := by
      filter_upwards [isOpen_ball.mem_nhds hpoint] with other hother
      exact hfirstAgree other (ball_subset_closedBall hother)
    have hdiff (other : CoordinateSpace dimension)
        (hother : other ∈ ({point, reflection normal point} : Set (CoordinateSpace dimension)))
        (hpositive : 0 < other normal) : DifferentiableAt ℝ firstJet other := by
      have hball : other ∈ closedBall base radius := by
        rcases Set.mem_insert_iff.mp hother with rfl | hother
        · exact ball_subset_closedBall hpoint
        · rw [Set.mem_singleton_iff] at hother
          rw [hother]
          simpa only [mem_closedBall, reflection_dist_center normal base hbase] using
            ball_subset_closedBall hpoint
      exact ((hfirstJet other ⟨hball, hpositive.le⟩).differentiableWithinAt (by norm_num)).differentiableAt
        (closedUpperHalfSpace_mem_nhds normal hpositive)
    change fderiv ℝ first point (EuclideanSpace.single direction 1) = _
    rw [hgerm.fderiv_eq]
    change partialD direction (signedExtension normal sign firstJet) point = _
    rw [partialD_signedExtension_of_ne normal direction sign firstJet hnonzero hdiff]
    exact (projected_jet_signedExtension_eq normal (sign * reflectionSign normal direction)
      base hbase radius hradius (secondJet direction) (ball_subset_closedBall hpoint)).symm
  refine ⟨first, firstConstant, |rawFirstBound|, ∑ direction, rawSecondBound direction,
    ∑ direction, (secondConstant direction : ℝ), second, third, abs_nonneg _,
    Finset.sum_nonneg (s := Finset.univ) (fun direction _ => hsecondBoundNonnegative direction),
    Finset.sum_nonneg (s := Finset.univ) (fun direction _ => (secondConstant direction).coe_nonneg),
    hfirst, (fun point => (hfirstBound point).trans (le_abs_self _)), hfirstAgree,
    (fun direction => BoundaryH3.weakBddPair_of_lipschitz direction hfirst
      ⟨rawFirstBound, Eventually.of_forall hfirstBound⟩), hfirstDerivative, ?_, hpair, ?_⟩
  · intro direction point
    exact (hsecondAll direction point).trans (Finset.single_le_sum
      (fun next _ => hsecondBoundNonnegative next) (Finset.mem_univ direction))
  · intro next direction point
    exact (hthirdAll next direction point).trans (Finset.single_le_sum
      (fun index _ => (secondConstant index).coe_nonneg) (Finset.mem_univ direction))

end JSPPenrose.NeumannReflection

namespace JSPPenrose.BoundaryH4

open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NeumannReflection

variable {dimension : ℕ}

/-- Fixed coefficient data for differentiating the reflected equation
first in `tangent`, then in any other tangential direction. The field
`second` is a local representative of the divergence of `first`. -/
structure TwiceTangentialCoefficientData
    (operator : EllipticCoeff dimension) (normal tangent : Fin dimension)
    (base : CoordinateSpace dimension) (radius : ℝ) where
  first : Fin dimension → Fin dimension → CoordinateSpace dimension → ℝ
  second : Fin dimension → Fin dimension → CoordinateSpace dimension → ℝ
  third : Fin dimension → Fin dimension → Fin dimension → CoordinateSpace dimension → ℝ
  firstBound : ℝ
  firstDerivativeBound : ℝ
  secondBound : ℝ
  thirdBound : ℝ
  firstBound_nonneg : 0 ≤ firstBound
  firstDerivativeBound_nonneg : 0 ≤ firstDerivativeBound
  secondBound_nonneg : 0 ≤ secondBound
  thirdBound_nonneg : 0 ≤ thirdBound
  first_eq : ∀ row column, coeffDa operator tangent row column
    =ᵐ[volume.restrict (ball base radius)] first row column
  firstPair : ∀ direction row column,
    WeakBddPair direction (first row column) (partialD direction (first row column))
  first_bound : ∀ row column, ∀ᵐ point ∂volume, |first row column point| ≤ firstBound
  firstDerivative_bound : ∀ direction row column, ∀ᵐ point ∂volume,
    |partialD direction (first row column) point| ≤ firstDerivativeBound
  second_eq : ∀ row column, partialD column (first row column)
    =ᵐ[volume.restrict (ball base radius)] second row column
  secondPair : ∀ direction row column, direction ≠ normal →
    WeakBddPair direction (second row column) (third direction row column)
  second_bound : ∀ row column, ∀ᵐ point ∂volume, |second row column point| ≤ secondBound
  third_bound : ∀ direction row column, ∀ᵐ point ∂volume,
    |third direction row column point| ≤ thirdBound

/-- This bundle depends on the actual coefficient matrix, its one-sided
C3 regularity, and the chosen ball. No solution or derivative estimate
enters its construction. -/
theorem exists_twiceTangentialCoefficientData
    (operator : EllipticCoeff dimension)
    (normal tangent : Fin dimension) (htangent : tangent ≠ normal)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (radius outerRadius : ℝ) (hradius : 0 ≤ radius) (houter : radius < outerRadius)
    (matrix : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ)
    (hregular : ∀ row column, ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 3 (fun other => matrix other row column)
        (closedUpperHalfSpace normal) point)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point ∈ ball base outerRadius, point normal = 0 → matrix point row column = 0)
    (hoperator : ∀ point ∈ ball base radius,
      operator.a point = reflectedMatrix normal matrix point) :
    Nonempty (TwiceTangentialCoefficientData operator normal tangent base radius) := by
  classical
  let Pair := Fin dimension × Fin dimension
  have hexists (pair : Pair) := exists_second_tangential_multiplier_data
    normal tangent htangent base hbase radius outerRadius hradius houter
    (reflectionSign normal pair.1 * reflectionSign normal pair.2)
    (reflectionSign_product_cases normal pair.1 pair.2)
    (fun point => matrix point pair.1 pair.2) (hregular pair.1 pair.2)
    (fun hnegative => hmixed pair.1 pair.2
      (reflectionSign_product_ne_one normal pair.1 pair.2 hnegative))
  choose first firstConstant firstBound secondBound thirdBound second third
    hfirstNonnegative hsecondNonnegative hthirdNonnegative hfirstLipschitz
    hfirstBound hfirstAgree hfirstPair hsecondAgree hsecondBound hsecondPair hthirdBound
    using hexists
  have hfirstDerivativeBound (direction : Fin dimension) (pair : Pair)
      (point : CoordinateSpace dimension) :
      |partialD direction (first pair) point| ≤ ∑ pair : Pair, (firstConstant pair : ℝ) :=
    (BoundaryH3.partialD_abs_le_of_lipschitz direction (hfirstLipschitz pair) point).trans
      (Finset.single_le_sum (fun next _ => (firstConstant next).coe_nonneg) (Finset.mem_univ pair))
  refine ⟨{
    first := fun row column => first (row, column)
    second := fun row column => second (row, column) column
    third := fun direction row column => third (row, column) direction column
    firstBound := ∑ pair : Pair, firstBound pair
    firstDerivativeBound := ∑ pair : Pair, (firstConstant pair : ℝ)
    secondBound := ∑ pair : Pair, secondBound pair
    thirdBound := ∑ pair : Pair, thirdBound pair
    firstBound_nonneg := Finset.sum_nonneg (fun pair _ => hfirstNonnegative pair)
    firstDerivativeBound_nonneg := Finset.sum_nonneg (fun pair _ => (firstConstant pair).coe_nonneg)
    secondBound_nonneg := Finset.sum_nonneg (fun pair _ => hsecondNonnegative pair)
    thirdBound_nonneg := Finset.sum_nonneg (fun pair _ => hthirdNonnegative pair)
    first_eq := ?_
    firstPair := fun direction row column => hfirstPair (row, column) direction
    first_bound := ?_
    firstDerivative_bound := fun direction row column =>
      Eventually.of_forall (hfirstDerivativeBound direction (row, column))
    second_eq := fun row column => hsecondAgree (row, column) column
    secondPair := fun direction row column hdirection => hsecondPair (row, column) direction column hdirection
    second_bound := ?_
    third_bound := ?_
  }⟩
  · intro row column
    exact coeffDa_reflected_tangent_ae_eq normal tangent htangent base hbase radius matrix
      (fun row column point hpoint => (hregular row column point hpoint).of_le (by norm_num))
      operator hoperator (fun row column => first (row, column))
      (fun row column => hfirstAgree (row, column)) row column
  · intro row column
    refine Eventually.of_forall fun point => (hfirstBound (row, column) point).trans ?_
    exact Finset.single_le_sum (fun pair _ => hfirstNonnegative pair) (Finset.mem_univ (row, column))
  · intro row column
    refine Eventually.of_forall fun point => (hsecondBound (row, column) column point).trans ?_
    exact Finset.single_le_sum (fun pair _ => hsecondNonnegative pair) (Finset.mem_univ (row, column))
  · intro direction row column
    refine Eventually.of_forall fun point => (hthirdBound (row, column) direction column point).trans ?_
    exact Finset.single_le_sum (fun pair _ => hthirdNonnegative pair) (Finset.mem_univ (row, column))

end JSPPenrose.BoundaryH4
