module

public import JSPPenrose.ShearedScalarSourceL2
public import JSPPenrose.ShearedScalarWeakSolution
public import JSPPenrose.BoundaryThirdDerivativeCoefficients

/-!
The actual one-sided sheared metric supplies a fixed reflected elliptic
operator and its boundary third-derivative coefficient data. The coefficient
orientation agrees with the scalar weak equation. All choices precede the
scalar unknown, and regularity at the face is one-sided.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold Matrix MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold NNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose

def transposedWeightedInverseMetric (metric : TensorField) : TensorField :=
  fun point => (weightedInverseMetric metric point).transpose

theorem transposedWeightedInverseMetric_eq {metric : TensorField} {point : SpatialPoint}
    (hpositive : (metric point).PosDef) :
    transposedWeightedInverseMetric metric point = weightedInverseMetric metric point := by
  ext row column
  simp only [transposedWeightedInverseMetric, Matrix.transpose_apply, weightedInverseMetric,
    Matrix.smul_apply, smul_eq_mul]
  rw [hpositive.inv.isHermitian.isSymm.apply row column]

namespace NeumannReflection

open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem reflectedMatrix_eq_on_ball_of_upper_eq
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius : ℝ) (first second : TensorField)
    (hequal : ∀ point ∈ Metric.closedBall base radius ∩ closedUpperHalfSpace normal,
      first point = second point) :
    ∀ point ∈ Metric.ball base radius,
      reflectedMatrix normal first point = reflectedMatrix normal second point := by
  intro point hpoint
  ext row column
  by_cases hnonnegative : 0 ≤ point normal
  · simp only [reflectedMatrix, signedExtension_of_nonneg normal _ _ hnonnegative]
    rw [hequal point ⟨Metric.ball_subset_closedBall hpoint, hnonnegative⟩]
  · have hnegative : point normal < 0 := lt_of_not_ge hnonnegative
    have hreflected : reflection normal point ∈
        Metric.closedBall base radius ∩ closedUpperHalfSpace normal := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, reflection_dist_center normal base hbase]
        exact (Metric.mem_ball.mp hpoint).le
      · change 0 ≤ reflection normal point normal
        rw [reflection_apply_normal]
        exact neg_nonneg.mpr hnegative.le
    simp only [reflectedMatrix, signedExtension_of_neg normal _ _ hnegative]
    rw [hequal _ hreflected]

theorem exists_reflected_operator_of_smooth_halfBall_metric
    (metric : TensorField) (base : SpatialPoint) (hbase : base 0 = 0)
    (outerRadius : ℝ) (houterRadius : 0 ≤ outerRadius)
    (hmetric : ∀ point ∈ Metric.closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ ∞ metric (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hpositive : ∀ point ∈ Metric.closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      (metric point).PosDef)
    (hmixed : ∀ row column, ¬(row = 0 ↔ column = 0) →
      ∀ point ∈ Metric.closedBall base outerRadius, point 0 = 0 →
        transposedWeightedInverseMetric metric point row column = 0) :
    ∃ extension : TensorField, ∃ operator : FullEllipticOp 3,
      Nonempty (IsLipCoeff operator.toEllipticCoeff) ∧
      operator.a = reflectedMatrix 0 extension ∧
      operator.b = (fun _ _ => 0) ∧ operator.c = (fun _ => 0) ∧
      (∀ point ∈ Metric.closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
        extension point = transposedWeightedInverseMetric metric point) ∧
      (∀ point ∈ Metric.ball base outerRadius,
        operator.a point = reflectedMatrix 0 (transposedWeightedInverseMetric metric) point) ∧
      ∀ radius middleRadius, 0 ≤ radius → radius < middleRadius → middleRadius < outerRadius →
        Nonempty (BoundaryH3.BoundaryThirdDerivativeCoefficients operator base radius middleRadius) := by
  let compact := Metric.closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let matrix := transposedWeightedInverseMetric metric
  have hcompact : IsCompact compact := (isCompact_closedBall base outerRadius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hnonempty : compact.Nonempty := by
    refine ⟨base, Metric.mem_closedBall_self houterRadius, ?_⟩
    change 0 ≤ base 0
    exact hbase.ge
  have hmetricContinuous : ContinuousOn metric compact := fun point hpoint =>
    ((hmetric point hpoint).continuousWithinAt).mono inter_subset_right
  have hentryRegular (row column : SpatialIndex) (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ (fun other => matrix other row column)
        (closedUpperHalfSpace (0 : SpatialIndex)) point := by
    have hweighted := weightedInverseMetric_contDiffWithinAt (hmetric point hpoint)
      (hpositive point hpoint).det_pos
    exact (tensorEntryMap column row).contDiff.contDiffAt.comp_contDiffWithinAt point hweighted
  have hmatrixContinuous : ContinuousOn matrix compact := by
    intro point hpoint
    have hregular : ContDiffWithinAt ℝ ∞ matrix (closedUpperHalfSpace (0 : SpatialIndex)) point :=
      contDiffWithinAt_pi.mpr fun row => contDiffWithinAt_pi.mpr fun column =>
        hentryRegular row column point hpoint
    exact hregular.continuousWithinAt.mono inter_subset_right
  obtain ⟨entryBound, hentryBound⟩ := hcompact.exists_bound_of_continuousOn hmatrixContinuous
  let bound := max entryBound 0
  have hbound : 0 ≤ bound := le_max_right _ _
  have hentries (point : SpatialPoint) (hpoint : point ∈ compact) (row column : SpatialIndex) :
      |matrix point row column| ≤ bound := by
    have hentry : ‖matrix point row column‖ ≤ ‖matrix point‖ := Matrix.norm_apply_le_norm _
    rw [Real.norm_eq_abs] at hentry
    exact hentry.trans ((hentryBound point hpoint).trans (le_max_left _ _))
  obtain ⟨ellipticity, hellipticity, _, _, hcoercive, _⟩ :=
    exists_weighted_principal_bounds_of_continuousOn metric compact hcompact hnonempty
      hmetricContinuous hpositive
  have helliptic (point : SpatialPoint) (hpoint : point ∈ compact) (vector : SpatialIndex → ℝ) :
      ellipticity * ∑ row, vector row ^ 2 ≤
        ∑ row, ∑ column, matrix point row column * vector row * vector column := by
    have h := hcoercive point hpoint (WithLp.toLp 2 vector)
    have hoperator : Elliptic.matrixCLM (matrix point) =
        Real.sqrt (metric point).det • coordinatePrincipal metric point := by
      rw [show matrix point = weightedInverseMetric metric point from
        transposedWeightedInverseMetric_eq (hpositive point hpoint)]
      simp only [weightedInverseMetric, coordinatePrincipal, Elliptic.matrixCLM, map_smul]
    rw [← hoperator, real_inner_comm, Elliptic.matrixCLM, Matrix.inner_toEuclideanCLM,
      EuclideanSpace.real_norm_sq_eq] at h
    simpa only [PiLp.toLp_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
      mul_assoc, mul_left_comm, mul_comm] using h
  have hregular (row column : SpatialIndex) : ContDiffOn ℝ 1 (fun point => matrix point row column) compact :=
    fun point hpoint => ((hentryRegular row column point hpoint).of_le (by simp)).mono inter_subset_right
  obtain ⟨extension, operator, hlipschitz, hprincipal, htransport, hzeroth, hextension⟩ :=
    exists_reflected_operator_of_compact_coefficient 0 base hbase outerRadius houterRadius
      matrix hregular ellipticity bound hellipticity hbound hentries helliptic hmixed
  have hlocal (point : SpatialPoint) (hpoint : point ∈ Metric.ball base outerRadius) :
      operator.a point = reflectedMatrix 0 matrix point := by
    rw [hprincipal]
    exact reflectedMatrix_eq_on_ball_of_upper_eq 0 base hbase outerRadius extension matrix hextension point hpoint
  refine ⟨extension, operator, hlipschitz, hprincipal, htransport, hzeroth, hextension, hlocal, ?_⟩
  intro radius middleRadius hradius hradii hmiddle
  obtain ⟨hlipschitz'⟩ := hlipschitz
  apply BoundaryH3.exists_boundaryThirdDerivativeCoefficients operator hlipschitz' matrix base hbase
    radius middleRadius outerRadius hradius hradii hmiddle
  · intro row column point hpoint
    exact (hentryRegular row column point
      ⟨Metric.closedBall_subset_closedBall hmiddle.le hpoint.1, hpoint.2⟩).of_le (by simp)
  · intro row column hparity point hpoint hzero
    exact hmixed row column hparity point (Metric.ball_subset_closedBall hpoint) hzero
  · exact hlocal

end NeumannReflection

namespace BoundaryPoint

open EllipticPdes.Sobolev EllipticPdes.Regularity
open NeumannReflection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_positive_closedBall_in_shear_source
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint) {base : SpatialPoint}
    (hbase : base ∈ change.source) :
    ∃ radius > (0 : ℝ), Metric.closedBall base radius ⊆ change.source :=
  Metric.nhds_basis_closedBall.mem_iff.mp (change.open_source.mem_nhds hbase)

theorem exists_sheared_reflected_operator_and_boundary_coefficients
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0 (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hforward : ContDiffOn ℝ ∞ change change.source) (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hcoefficient : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3)) (extChartAt (𝓡∂ 3) center.val).target)
    (base : SpatialPoint) (hbase : base 0 = 0) (outerRadius : ℝ) (houterRadius : 0 ≤ outerRadius)
    (hsource : Metric.closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex) ⊆ change.source) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
    ∃ extension : TensorField, ∃ operator : FullEllipticOp 3,
      Nonempty (IsLipCoeff operator.toEllipticCoeff) ∧
      operator.a = reflectedMatrix 0 extension ∧
      operator.b = (fun _ _ => 0) ∧ operator.c = (fun _ => 0) ∧
      (∀ point ∈ Metric.closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
        extension point = transposedWeightedInverseMetric metric point) ∧
      (∀ point ∈ Metric.ball base outerRadius,
        operator.a point = reflectedMatrix 0 (transposedWeightedInverseMetric metric) point) ∧
      ∀ radius middleRadius, 0 ≤ radius → radius < middleRadius → middleRadius < outerRadius →
        Nonempty (BoundaryH3.BoundaryThirdDerivativeCoefficients operator base radius middleRadius) := by
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
  let compact := Metric.closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  have hregular (point : SpatialPoint) (hpoint : point ∈ compact) : ContDiffAt ℝ ∞ coefficient point :=
    (hcoefficient point (hsource hpoint)).contDiffAt (change.open_source.mem_nhds (hsource hpoint))
  have htarget (point : SpatialPoint) (hpoint : point ∈ compact) :
      BoundaryShear.shearMap 0 coefficient point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
    rw [← hformula]
    apply hmaps
    refine ⟨hsource hpoint, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hpoint.2
  have hmetric (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ metric (closedUpperHalfSpace (0 : SpatialIndex)) point := by
    have h := pulledBackBoundaryMetric_contDiffWithinAt center data coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) (hregular point hpoint) (htarget point hpoint)
    simpa only [range_modelWithCornersEuclideanHalfSpace, closedUpperHalfSpace] using h
  have hpositive (point : SpatialPoint) (hpoint : point ∈ compact) : (metric point).PosDef :=
    pulledBackBoundaryMetric_posDef center data coefficient (htarget point hpoint)
      (BoundaryShear.shearDerivative_injective_of_chart coefficient change hformula hforward hinverse
        (hsource hpoint) ((hregular point hpoint).differentiableAt (by simp)))
  apply exists_reflected_operator_of_smooth_halfBall_metric metric base hbase outerRadius houterRadius hmetric hpositive
  intro row column hparity point hball hzero
  have hcompact : point ∈ compact := by
    refine ⟨hball, ?_⟩
    change 0 ≤ point 0
    exact hzero.ge
  have htargetPoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
    have h := htarget point hcompact
    rwa [BoundaryShear.shearMap_fix_interface 0 coefficient point hzero] at h
  have hmixed := BoundaryShear.actual_pulledBackMetric_inverse_mixed_zero 0
    (metricInBoundaryCoordinates center data) hzero (metricInBoundaryCoordinates_posDef center data htargetPoint)
  change Real.sqrt (metric point).det * (metric point)⁻¹ column row = 0
  by_cases hrow : row = 0
  · have hcolumn : column ≠ 0 := by
      intro hcolumn
      exact hparity (iff_of_true hrow hcolumn)
    subst row
    rw [hmixed.1 column hcolumn, mul_zero]
  · have hcolumn : column = 0 := by
      by_contra hcolumn
      exact hparity (iff_of_false hrow hcolumn)
    subst column
    rw [hmixed.2 row hrow, mul_zero]

theorem exists_local_sheared_reflected_data
    (center : BoundaryPoint M) (data : SmoothInitialData M) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    let base := (extChartAt (𝓡∂ 3) center.val) center.val
    let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
    ∃ change : OpenPartialHomeomorph SpatialPoint SpatialPoint, ∃ outerRadius > (0 : ℝ),
      base ∈ change.source ∧ base ∈ change.target ∧
      (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0 coefficient ∧
      ContDiffOn ℝ ∞ change change.source ∧ ContDiffOn ℝ ∞ change.symm change.target ∧
      ContDiffOn ℝ ∞ coefficient change.source ∧
      MapsTo change (change.source ∩ range (𝓡∂ 3)) (extChartAt (𝓡∂ 3) center.val).target ∧
      Metric.closedBall base outerRadius ⊆ change.source ∧
      ∃ extension : TensorField, ∃ operator : FullEllipticOp 3,
        Nonempty (IsLipCoeff operator.toEllipticCoeff) ∧
        operator.a = reflectedMatrix 0 extension ∧
        operator.b = (fun _ _ => 0) ∧ operator.c = (fun _ => 0) ∧
        (∀ point ∈ Metric.closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
          extension point = transposedWeightedInverseMetric metric point) ∧
        (∀ point ∈ Metric.ball base outerRadius,
          operator.a point = reflectedMatrix 0 (transposedWeightedInverseMetric metric) point) ∧
        ∀ radius middleRadius, 0 ≤ radius → radius < middleRadius → middleRadius < outerRadius →
          Nonempty (BoundaryH3.BoundaryThirdDerivativeCoefficients operator base radius middleRadius) := by
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let base := (extChartAt (𝓡∂ 3) center.val) center.val
  obtain ⟨change, hbaseSource, hbaseTarget, hformula, hforward, hinverse, hcoefficient, hmaps⟩ :=
    exists_regular_boundary_shear_chart center data
  obtain ⟨outerRadius, houterRadius, hball⟩ := exists_positive_closedBall_in_shear_source change hbaseSource
  have hbase : base 0 = 0 :=
    height_on_boundary center center (_root_.mem_chart_source (EuclideanHalfSpace 3) center.val)
  have hdata := exists_sheared_reflected_operator_and_boundary_coefficients center data change
    hformula hforward hinverse hcoefficient hmaps base hbase outerRadius houterRadius.le
    (fun _ hpoint => hball hpoint.1)
  exact ⟨change, outerRadius, houterRadius, hbaseSource, hbaseTarget, hformula, hforward,
    hinverse, hcoefficient, hmaps, hball, hdata⟩

end BoundaryPoint

end JSPPenrose
