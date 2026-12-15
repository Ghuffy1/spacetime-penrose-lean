module

public import JSPPenrose.BoundaryThirdDerivatives

/-!
Fixed coefficient data for boundary H3 regularity, constructed from a C2
matrix on the upper half-space and a Lipschitz reflected operator that
agrees with it locally. All multiplier extensions are fixed before the
scalar solution is chosen.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal

namespace JSPPenrose.BoundaryH3

open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NeumannReflection JSPPenrose.WeakNormalRecovery

theorem partialD_abs_le_of_lipschitz {dimension : ℕ}
    (direction : Fin dimension) {function : EuclideanSpace ℝ (Fin dimension) → ℝ}
    {constant : ℝ≥0} (hfunction : LipschitzWith constant function)
    (point : EuclideanSpace ℝ (Fin dimension)) :
    |partialD direction function point| ≤ constant := by
  have hderivative := norm_fderiv_le_of_lipschitz ℝ hfunction (x₀ := point)
  have happly := (fderiv ℝ function point).le_opNorm (EuclideanSpace.single direction (1 : ℝ))
  simp only [PiLp.norm_single, norm_one, mul_one] at happly
  simpa only [partialD, Real.norm_eq_abs] using happly.trans hderivative

theorem exists_bounds_comp_upperHalfBallProjection {dimension : ℕ}
    (normal : Fin dimension) (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (radius : ℝ) (hradius : 0 ≤ radius) (function : CoordinateSpace dimension → ℝ)
    (hfunction : ContDiffOn ℝ 1 function
      (closedBall base radius ∩ closedUpperHalfSpace normal)) :
    ∃ constant : ℝ≥0, ∃ bound : ℝ, 0 ≤ bound ∧
      LipschitzWith constant (function ∘ upperHalfBallProjection normal base radius hradius) ∧
      ∀ point, |function (upperHalfBallProjection normal base radius hradius point)| ≤ bound := by
  let region := closedBall base radius ∩ closedUpperHalfSpace normal
  have hcompact : IsCompact region := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have hconvex : Convex ℝ region := (convex_closedBall base radius).inter
    ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj normal).toLinearMap)
  obtain ⟨constant, hlipschitz⟩ := hfunction.exists_lipschitzOnWith one_ne_zero hconvex hcompact
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hfunction.continuousOn
  have hprojection (point : CoordinateSpace dimension) :
      upperHalfBallProjection normal base radius hradius point ∈ region :=
    upperHalfBallProjection_mem normal base hbase radius hradius point
  refine ⟨constant, max bound 0, le_max_right _ _, ?_, ?_⟩
  · have h := hlipschitz.comp
      ((upperHalfBallProjection_lipschitzWith normal base radius hradius).lipschitzOnWith (s := univ))
      (fun point _ => hprojection point)
    simpa only [mul_one] using lipschitzOnWith_univ.mp h
  · intro point
    calc
      |function (upperHalfBallProjection normal base radius hradius point)| ≤ bound := by
        simpa only [Real.norm_eq_abs] using hbound _ (hprojection point)
      _ ≤ max bound 0 := le_max_left _ _

theorem coeffDa_eq_withinPartial_of_reflected
    (operator : FullEllipticOp 3) (matrix : TensorField)
    (base : SpatialPoint) (radius : ℝ)
    (hoperator : ∀ point ∈ ball base radius, operator.a point = reflectedMatrix 0 matrix point)
    (direction row column : SpatialIndex) {point : SpatialPoint}
    (hpoint : point ∈ ball base radius) (hpositive : 0 < point 0) :
    coeffDa operator.toEllipticCoeff direction row column point =
      withinPartial 0 direction (fun other => matrix other row column) point := by
  have hlocal : (fun other => operator.a other row column) =ᶠ[𝓝 point]
      (fun other => matrix other row column) := by
    filter_upwards [isOpen_ball.mem_nhds hpoint,
      (isOpen_lt continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous).mem_nhds hpositive]
      with other hball hupper
    rw [hoperator other hball]
    exact signedExtension_of_nonneg 0 _ _ hupper.le
  change fderiv ℝ (fun other => operator.a other row column) point
    (EuclideanSpace.single direction 1) = _
  rw [hlocal.fderiv_eq, withinPartial_eq_partialDerivative 0 direction _ hpositive]
  rfl

theorem exists_boundaryThirdDerivativeCoefficients
    (operator : FullEllipticOp 3) (hlipschitz : IsLipCoeff operator.toEllipticCoeff)
    (matrix : TensorField) (base : SpatialPoint) (hbase : base 0 = 0)
    (radius middleRadius outerRadius : ℝ) (hradius : 0 ≤ radius)
    (hradii : radius < middleRadius) (houter : middleRadius < outerRadius)
    (hregular : ∀ row column, ∀ point ∈ closedBall base middleRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 2 (fun other => matrix other row column)
        (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hmixed : ∀ row column, ¬(row = 0 ↔ column = 0) →
      ∀ point ∈ ball base outerRadius, point 0 = 0 → matrix point row column = 0)
    (hoperator : ∀ point ∈ ball base outerRadius, operator.a point = reflectedMatrix 0 matrix point) :
    Nonempty (BoundaryThirdDerivativeCoefficients operator base radius middleRadius) := by
  classical
  have hmiddle : 0 ≤ middleRadius := hradius.trans hradii.le
  let Tangent := {direction : SpatialIndex // direction ≠ 0}
  have htangential (direction : Tangent) := exists_bounded_lipschitz_reflected_tangent
    0 direction.val direction.property base hbase middleRadius outerRadius hmiddle houter matrix hregular hmixed
  choose tangentField tangentLipschitz tangentBound tangentRegular tangentBounded tangentAgree using htangential
  let firstCoefficient (direction row column : SpatialIndex) : SpatialPoint → ℝ :=
    if h : direction ≠ 0 then tangentField ⟨direction, h⟩ row column else fun _ => 0
  let secondCoefficient (direction row column : SpatialIndex) : SpatialPoint → ℝ :=
    partialD column (firstCoefficient direction row column)
  let firstBound : ℝ := ∑ direction : Tangent, |tangentBound direction|
  let secondBound : ℝ := ∑ direction : Tangent, (tangentLipschitz direction : ℝ)
  have hfirstRegular (direction : SpatialIndex) (hdirection : direction ≠ 0) (row column : SpatialIndex) :
      LipschitzWith (tangentLipschitz ⟨direction, hdirection⟩) (firstCoefficient direction row column) := by
    simpa only [firstCoefficient, dite_eq_left hdirection] using tangentRegular ⟨direction, hdirection⟩ row column
  have hfirstBound (direction : SpatialIndex) (hdirection : direction ≠ 0) (row column : SpatialIndex)
      (point : SpatialPoint) : |firstCoefficient direction row column point| ≤ firstBound := by
    have hbound := tangentBounded ⟨direction, hdirection⟩ point row column
    simp only [firstCoefficient, dite_eq_left hdirection]
    exact hbound.trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun direction _ => abs_nonneg (tangentBound direction))
        (Finset.mem_univ (⟨direction, hdirection⟩ : Tangent))))
  have hsecondBound (direction : SpatialIndex) (hdirection : direction ≠ 0) (row column : SpatialIndex)
      (point : SpatialPoint) : |secondCoefficient direction row column point| ≤ secondBound := by
    exact (partialD_abs_le_of_lipschitz column (hfirstRegular direction hdirection row column) point).trans
      (Finset.single_le_sum (fun direction _ => (tangentLipschitz direction).coe_nonneg)
        (Finset.mem_univ (⟨direction, hdirection⟩ : Tangent)))
  have hfirstEqual (direction : SpatialIndex) (hdirection : direction ≠ 0) (row column : SpatialIndex) :
      coeffDa operator.toEllipticCoeff direction row column =ᵐ[volume.restrict (ball base middleRadius)]
        firstCoefficient direction row column := by
    have h := coeffDa_reflected_tangent_ae_eq 0 direction hdirection base hbase middleRadius matrix hregular
      operator.toEllipticCoeff (fun point hpoint => hoperator point (ball_subset_ball houter.le hpoint))
      (tangentField ⟨direction, hdirection⟩) (tangentAgree ⟨direction, hdirection⟩) row column
    simpa only [firstCoefficient, dite_eq_left hdirection] using h
  let compact := closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  have hcompactMiddle : compact ⊆ closedBall base middleRadius ∩ closedUpperHalfSpace (0 : SpatialIndex) :=
    fun _ hpoint => ⟨closedBall_subset_closedBall hradii.le hpoint.1, hpoint.2⟩
  have hrawRegular (row column : SpatialIndex) : ContDiffOn ℝ 1 (fun point => matrix point row column) compact := by
    intro point hpoint
    exact ((hregular row column point (hcompactMiddle hpoint)).of_le (by norm_num)).mono inter_subset_right
  have hrawDerivativeRegular (row column : SpatialIndex) :
      ContDiffOn ℝ 1 (withinPartial 0 column (fun point => matrix point row column)) compact :=
    (withinPartial_contDiffOn_halfBall 0 column base middleRadius (hregular row column)).mono hcompactMiddle
  let normalLocal : NormalRecoveryTerm (0 : SpatialIndex) → SpatialPoint → ℝ
    | Sum.inl _ => fun _ => -1
    | Sum.inr (Sum.inl pair) => fun point => -withinPartial 0 pair.2 (fun other => matrix other pair.1 pair.2) point
    | Sum.inr (Sum.inr pair) => fun point => -matrix point pair.val.1 pair.val.2
  have hnormalLocal (index : NormalRecoveryTerm (0 : SpatialIndex)) :
      ContDiffOn ℝ 1 (normalLocal index) compact := by
    rcases index with sourceTerm | pair | pair
    · exact contDiffOn_const
    · exact (hrawDerivativeRegular pair.1 pair.2).neg
    · exact (hrawRegular pair.val.1 pair.val.2).neg
  have hnormalBounds (index : NormalRecoveryTerm (0 : SpatialIndex)) :=
    exists_bounds_comp_upperHalfBallProjection 0 base hbase radius hradius (normalLocal index) (hnormalLocal index)
  choose normalLipschitz normalBound normalBoundNonnegative normalRegular normalBounded using hnormalBounds
  let projection := upperHalfBallProjection (0 : SpatialIndex) base radius hradius
  let normalWeights (index : NormalRecoveryTerm (0 : SpatialIndex)) : SpatialPoint → ℝ := normalLocal index ∘ projection
  let normalWeightDerivatives (index : NormalRecoveryTerm (0 : SpatialIndex)) : SpatialPoint → ℝ :=
    partialD 0 (normalWeights index)
  have hprojectionFix (point : SpatialPoint) (hpoint : point ∈ openUpperHalfBall 0 base radius) :
      projection point = point := upperHalfBallProjection_eq_self 0 base radius hradius
        ⟨ball_subset_closedBall hpoint.1, by
          change 0 ≤ point 0
          exact (show 0 < point 0 from hpoint.2).le⟩
  have hoperatorWithin (point : SpatialPoint) (hpoint : point ∈ compact) (row column : SpatialIndex) :
      (fun other => operator.a other row column) =ᶠ[𝓝[closedUpperHalfSpace (0 : SpatialIndex)] point]
        (fun other => matrix other row column) := by
    have hball : point ∈ ball base outerRadius := closedBall_subset_ball (hradii.trans houter) hpoint.1
    have hnhds : ball base outerRadius ∈ 𝓝 point := isOpen_ball.mem_nhds hball
    have hwithin : ball base outerRadius ∈ 𝓝[closedUpperHalfSpace (0 : SpatialIndex)] point :=
      mem_nhdsWithin_of_mem_nhds hnhds
    filter_upwards [hwithin, self_mem_nhdsWithin] with other hother hupper
    rw [hoperator other hother]
    exact signedExtension_of_nonneg 0 _ _ hupper
  have hdiagonal (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 1 (fun other => operator.a other 0 0) (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    ((hregular 0 0 point (hcompactMiddle hpoint)).of_le (by norm_num)).congr_of_eventuallyEq_of_mem
      (hoperatorWithin point hpoint 0 0) hpoint.2
  obtain ⟨diagonalBound, hdiagonalBoundNonnegative, hdiagonalBound⟩ :=
    exists_withinPartial_bound_halfBall 0 0 base radius (fun point => matrix point 0 0)
      (fun point hpoint => (hregular 0 0 point (hcompactMiddle hpoint)).of_le (by norm_num))
  have hdiagonalPartial (point : SpatialPoint) (hpoint : point ∈ compact) :
      withinPartial 0 0 (fun other => operator.a other 0 0) point =
        withinPartial 0 0 (fun other => matrix other 0 0) point :=
    congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (EuclideanSpace.single 0 1))
      ((hoperatorWithin point hpoint 0 0).fderivWithin_eq_of_mem hpoint.2)
  refine ⟨{
    firstCoefficient := firstCoefficient
    secondCoefficient := secondCoefficient
    firstBound := firstBound
    secondBound := secondBound
    firstBound_nonneg := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    secondBound_nonneg := Finset.sum_nonneg (fun direction _ => (tangentLipschitz direction).coe_nonneg)
    firstCoefficient_eq := hfirstEqual
    coefficientPair := fun direction hdirection row column =>
      weakBddPair_of_lipschitz column (hfirstRegular direction hdirection row column)
        ⟨firstBound, Eventually.of_forall (hfirstBound direction hdirection row column)⟩
    firstCoefficient_bound := fun direction hdirection row column =>
      Eventually.of_forall (hfirstBound direction hdirection row column)
    secondCoefficient_bound := fun direction hdirection row column =>
      Eventually.of_forall (hsecondBound direction hdirection row column)
    ellipticity := operator.lam
    normalBound := diagonalBound
    ellipticity_pos := operator.lam_pos
    normalBound_nonneg := hdiagonalBoundNonnegative
    diagonal_contDiff := hdiagonal
    diagonal_positive := fun point _ => le_of_ae_le_of_continuous
      (hlipschitz.lipschitzWith 0 0).continuous (operator.toEllipticCoeff.lam_le_diag 0) point
    diagonal_derivative_bound := by
      intro point hpoint
      rw [hdiagonalPartial point hpoint]
      exact hdiagonalBound point hpoint
    normalWeights := normalWeights
    normalWeightDerivatives := normalWeightDerivatives
    normalWeightBounds := normalBound
    normalDerivativeBounds := fun index => (normalLipschitz index : ℝ)
    normalWeightBounds_nonneg := normalBoundNonnegative
    normalDerivativeBounds_nonneg := fun index => (normalLipschitz index).coe_nonneg
    normalWeightPair := fun index => weakBddPair_of_lipschitz 0 (normalRegular index)
      ⟨normalBound index, Eventually.of_forall (normalBounded index)⟩
    normalWeights_bound := fun index => Eventually.of_forall (normalBounded index)
    normalWeightDerivatives_bound := fun index =>
      Eventually.of_forall (partialD_abs_le_of_lipschitz 0 (normalRegular index))
    sourceWeight_eq := rfl
    gradientWeight_eq := by
      intro pair
      filter_upwards [ae_restrict_mem (isOpen_openUpperHalfBall 0 base radius).measurableSet]
        with point hpoint
      change -withinPartial 0 pair.2 (fun other => matrix other pair.1 pair.2) (projection point) = _
      rw [hprojectionFix point hpoint]
      rw [coeffDa_eq_withinPartial_of_reflected operator matrix base outerRadius hoperator
        pair.2 pair.1 pair.2 (ball_subset_ball (hradii.trans houter).le hpoint.1) hpoint.2]
    hessianWeight_eq := by
      intro pair
      filter_upwards [ae_restrict_mem (isOpen_openUpperHalfBall 0 base radius).measurableSet]
        with point hpoint
      change -matrix (projection point) pair.val.1 pair.val.2 = _
      rw [hprojectionFix point hpoint, hoperator point (ball_subset_ball (hradii.trans houter).le hpoint.1)]
      rw [reflectedMatrix, signedExtension_of_nonneg 0 _ _ hpoint.2.le]
  }⟩

end JSPPenrose.BoundaryH3
