module

public import JSPPenrose.ReflectedTangentialCoefficient

public import JSPPenrose.ReflectedViscousCoefficients
public import JSPPenrose.ReflectedCoefficientExtension
public import JSPPenrose.BoundaryScalarFlux

/-!
A smooth positive metric on a compact upper half-ball supplies global
Lipschitz inverse-metric and density coefficients by the actual metric
projection. The extension preserves their values and the vanishing
mixed entries on the flat face.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ViscousJangReflection

noncomputable section

open Filter Matrix MeasureTheory Metric Set
open scoped BigOperators Classical ContDiff RealInnerProductSpace Topology Matrix.Norms.Elementwise
open NeumannReflection

theorem exists_compact_viscous_coefficient_extension_at
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ) (hradius : 0 ≤ radius)
    (metric : TensorField)
    (hmetric : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ metric (closedUpperHalfSpace normal) point)
    (hpositive : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      (metric point).PosDef)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point ∈ closedBall base radius, point normal = 0 →
        (metric point)⁻¹ row column = 0) :
    ∃ extension : TensorField, ∃ density : SpatialPoint → ℝ,
      (∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
        extension point = (metric point)⁻¹ ∧ density point = Real.sqrt (metric point).det) ∧
      ∃ ellipticity > (0 : ℝ), ∃ densityLower > (0 : ℝ), ∃ densityUpper ≥ (0 : ℝ),
      ∃ matrixBound ≥ (0 : ℝ), ∃ matrixLip ≥ (0 : ℝ), ∃ densityLip ≥ (0 : ℝ),
        (∀ point, 0 ≤ point normal → (Elliptic.matrixCLM (extension point)).IsSymmetric) ∧
        (∀ point, 0 ≤ point normal → ∀ vector,
          ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (Elliptic.matrixCLM (extension point) vector) vector) ∧
        (∀ point, 0 ≤ point normal → ∀ row column, |extension point row column| ≤ matrixBound) ∧
        (∀ row column, ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
          |extension first row column - extension second row column| ≤ matrixLip * ‖first - second‖) ∧
        (∀ row column, ¬(row = normal ↔ column = normal) →
          ∀ point, point normal = 0 → extension point row column = 0) ∧
        (∀ point, 0 ≤ point normal → densityLower ≤ density point) ∧
        (∀ point, 0 ≤ point normal → |density point| ≤ densityUpper) ∧
        (∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
          |density first - density second| ≤ densityLip * ‖first - second‖) := by
  let compact := closedBall base radius ∩ closedUpperHalfSpace normal
  let inverseMetric : TensorField := fun point => (metric point)⁻¹
  let originalDensity := fun point => Real.sqrt (metric point).det
  let projection := upperHalfBallProjection normal base radius hradius
  let extension := inverseMetric ∘ projection
  let density := originalDensity ∘ projection
  have hcompact : IsCompact compact := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have hnonempty : compact.Nonempty := ⟨base, mem_closedBall_self hradius, by simpa only [closedUpperHalfSpace, Set.mem_setOf_eq, hbase] using (le_refl (0 : ℝ))⟩
  have hprojection : ∀ point, projection point ∈ compact :=
    upperHalfBallProjection_mem normal base hbase radius hradius
  have hprojectionEq : ∀ point ∈ compact, projection point = point :=
    fun point hpoint => upperHalfBallProjection_eq_self normal base radius hradius hpoint
  have hinverse : ∀ point ∈ compact, ContDiffWithinAt ℝ ∞ inverseMetric (closedUpperHalfSpace normal) point :=
    fun point hpoint => contDiffWithinAt_tensor_inverse (hmetric point hpoint) (hpositive point hpoint).det_pos.ne'
  have hinverseContinuous : ContinuousOn inverseMetric compact :=
    fun point hpoint => ((hinverse point hpoint).continuousWithinAt).mono inter_subset_right
  have hdensitySmooth : ContDiffOn ℝ 1 originalDensity compact := by
    intro point hpoint
    have hdet := contDiffWithinAt_tensor_det (fun row column =>
      (tensorEntryMap row column).contDiff.contDiffAt.comp_contDiffWithinAt point (hmetric point hpoint))
    exact ((hdet.sqrt (hpositive point hpoint).det_pos.ne').of_le (by simp)).mono inter_subset_right
  have hdensityContinuous : ContinuousOn originalDensity compact := hdensitySmooth.continuousOn
  have hmatrixContinuous : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨ellipticity, hellipticity, hcoercive⟩ :=
    Elliptic.exists_uniformlyElliptic_on_compact (fun point => Elliptic.matrixCLM (inverseMetric point))
      compact hcompact hnonempty (hmatrixContinuous.comp_continuousOn hinverseContinuous)
      (fun point hpoint => coordinatePrincipal_symmetric (hpositive point hpoint))
      (fun point hpoint vector hvector => coordinatePrincipal_positive (hpositive point hpoint) vector hvector)
  obtain ⟨minimum, hminimum, hdensityMinimum⟩ := hcompact.exists_isMinOn hnonempty hdensityContinuous
  have hminimumPositive : 0 < originalDensity minimum := Real.sqrt_pos.mpr (hpositive minimum hminimum).det_pos
  obtain ⟨rawDensityBound, hrawDensityBound⟩ := hcompact.exists_bound_of_continuousOn hdensityContinuous
  let densityUpper := max rawDensityBound 0
  obtain ⟨rawMatrixBound, hrawMatrixBound⟩ := hcompact.exists_bound_of_continuousOn hinverseContinuous
  let matrixBound := max rawMatrixBound 0
  obtain ⟨matrixLip, hmatrixLip⟩ := exists_entry_lipschitz_of_contDiffOn_halfBall normal
    base radius inverseMetric (fun row column point hpoint =>
      (((tensorEntryMap row column).contDiff.contDiffAt.comp_contDiffWithinAt point
        (hinverse point hpoint)).of_le (by simp)).mono inter_subset_right)
  have hconvex : Convex ℝ compact := (convex_closedBall base radius).inter
    ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj normal).toLinearMap)
  obtain ⟨densityLip, hdensityLip⟩ := hdensitySmooth.exists_lipschitzOnWith one_ne_zero hconvex hcompact
  have hmatrixExtended (row column : SpatialIndex) :
      LipschitzWith matrixLip (fun point => extension point row column) := by
    have h := (hmatrixLip row column).comp
      ((upperHalfBallProjection_lipschitzWith normal base radius hradius).lipschitzOnWith (s := univ))
      (fun point _ => hprojection point)
    simpa only [mul_one, extension, Function.comp_def] using lipschitzOnWith_univ.mp h
  have hdensityExtended : LipschitzWith densityLip density := by
    have h := hdensityLip.comp
      ((upperHalfBallProjection_lipschitzWith normal base radius hradius).lipschitzOnWith (s := univ))
      (fun point _ => hprojection point)
    simpa only [mul_one, density, Function.comp_def] using lipschitzOnWith_univ.mp h
  refine ⟨extension, density, ?_, ellipticity, hellipticity, originalDensity minimum, hminimumPositive,
    densityUpper, le_max_right _ _, matrixBound, le_max_right _ _, matrixLip, matrixLip.coe_nonneg,
    densityLip, densityLip.coe_nonneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro point hpoint
    simp only [extension, density, Function.comp_apply, hprojectionEq point hpoint, inverseMetric, originalDensity, and_self]
  · intro point _
    exact coordinatePrincipal_symmetric (hpositive _ (hprojection point))
  · intro point _ vector
    exact hcoercive.coercive _ (hprojection point) vector
  · intro point _ row column
    have hentry : |inverseMetric (projection point) row column| ≤ ‖inverseMetric (projection point)‖ :=
      by simpa only [Real.norm_eq_abs] using
        (Matrix.norm_apply_le_norm (inverseMetric (projection point)) (i := row) (j := column))
    exact hentry.trans ((hrawMatrixBound _ (hprojection point)).trans (le_max_left _ _))
  · intro row column first _ second _
    simpa only [dist_eq_norm, Real.norm_eq_abs] using (hmatrixExtended row column).dist_le_mul first second
  · intro row column hparity point hpoint
    exact hmixed row column hparity _ (hprojection point).1
      (upperHalfBallProjection_normal_zero normal base hbase radius hradius hpoint)
  · intro point _
    exact hdensityMinimum (hprojection point)
  · intro point _
    have bound := hrawDensityBound _ (hprojection point)
    rw [Real.norm_eq_abs] at bound
    change |originalDensity (projection point)| ≤ max rawDensityBound 0
    exact bound.trans (le_max_left _ _)
  · intro first _ second _
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hdensityExtended.dist_le_mul first second


theorem exists_compact_viscous_coefficient_extension
    (normal : SpatialIndex) (radius : ℝ) (hradius : 0 ≤ radius)
    (metric : TensorField)
    (hmetric : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ ∞ metric (closedUpperHalfSpace normal) point)
    (hpositive : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace normal,
      (metric point).PosDef)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point ∈ closedBall (0 : SpatialPoint) radius, point normal = 0 →
        (metric point)⁻¹ row column = 0) :
    ∃ extension : TensorField, ∃ density : SpatialPoint → ℝ,
      (∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace normal,
        extension point = (metric point)⁻¹ ∧ density point = Real.sqrt (metric point).det) ∧
      ∃ ellipticity > (0 : ℝ), ∃ densityLower > (0 : ℝ), ∃ densityUpper ≥ (0 : ℝ),
      ∃ matrixBound ≥ (0 : ℝ), ∃ matrixLip ≥ (0 : ℝ), ∃ densityLip ≥ (0 : ℝ),
        (∀ point, 0 ≤ point normal → (Elliptic.matrixCLM (extension point)).IsSymmetric) ∧
        (∀ point, 0 ≤ point normal → ∀ vector,
          ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (Elliptic.matrixCLM (extension point) vector) vector) ∧
        (∀ point, 0 ≤ point normal → ∀ row column, |extension point row column| ≤ matrixBound) ∧
        (∀ row column, ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
          |extension first row column - extension second row column| ≤ matrixLip * ‖first - second‖) ∧
        (∀ row column, ¬(row = normal ↔ column = normal) →
          ∀ point, point normal = 0 → extension point row column = 0) ∧
        (∀ point, 0 ≤ point normal → densityLower ≤ density point) ∧
        (∀ point, 0 ≤ point normal → |density point| ≤ densityUpper) ∧
        (∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
          |density first - density second| ≤ densityLip * ‖first - second‖) := by
  exact exists_compact_viscous_coefficient_extension_at normal (0 : SpatialPoint) (by simp)
    radius hradius metric hmetric hpositive hmixed

end

end JSPPenrose.ViscousJangReflection
