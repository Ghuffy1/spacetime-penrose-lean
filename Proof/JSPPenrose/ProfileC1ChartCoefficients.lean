module

public import JSPPenrose.ViscousJangCoefficientExtension
public import JSPPenrose.ArtificialSphereShear
public import JSPPenrose.InteriorMetricWeakModel

/-!
An orthogonalized chart with C1 prescribed data supplies global upper coefficients
for the same nonlinear profile on a smaller half-ball. The coefficient
values and mixed-face identities are preserved by the compact extension.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Matrix MeasureTheory Metric Set
open scoped BigOperators ContDiff Manifold Topology ENNReal RealInnerProductSpace
  Matrix.Norms.Elementwise
open NeumannReflection ViscousJangReflection
open EllipticPdes.Sobolev

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance finiteChartCoefficientMeasurableSpace : MeasurableSpace M := borel M
local instance finiteChartCoefficientBorelSpace : BorelSpace M := ⟨rfl⟩

theorem SmoothCoordinateChart.exists_C1_profile_dirichlet_coefficients
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall (0 : SpatialPoint) radius ⊆ chart.chart.target)
    (hface : ∀ row column, ¬(row = (0 : SpatialIndex) ↔ column = 0) →
      ∀ point ∈ closedBall (0 : SpatialPoint) radius, point (0 : SpatialIndex) = 0 →
        (chart.metricInCoordinates data point)⁻¹ row column = 0)
    (prescribed : M → ℝ) (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed) :
    ∃ matrix : TensorField, ∃ density prescribedExtension : SpatialPoint → ℝ,
      (∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
        matrix point = ((chart.metricInCoordinates data) point)⁻¹ ∧
        density point = Real.sqrt ((chart.metricInCoordinates data) point).det ∧
        prescribedExtension point = prescribed (chart.chart.symm point)) ∧
      Continuous density ∧ Continuous prescribedExtension ∧
      ∃ ellipticity > (0 : ℝ), ∃ densityLower > (0 : ℝ), ∃ densityUpper ≥ (0 : ℝ),
      ∃ matrixBound ≥ (0 : ℝ), ∃ matrixLip ≥ (0 : ℝ), ∃ densityLip ≥ (0 : ℝ),
      ∃ prescribedLip ≥ (0 : ℝ),
        (∀ point, 0 ≤ point (0 : SpatialIndex) → (matrix point).PosDef) ∧
        (∀ point, 0 ≤ point (0 : SpatialIndex) → ∀ vector : SpatialPoint,
          ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector)) ∧
        (∀ point, 0 ≤ point (0 : SpatialIndex) → ∀ row column,
          |matrix point row column| ≤ matrixBound) ∧
        (∀ row column, ∀ first, 0 ≤ first (0 : SpatialIndex) →
          ∀ second, 0 ≤ second (0 : SpatialIndex) →
            |matrix first row column - matrix second row column| ≤ matrixLip * ‖first - second‖) ∧
        (∀ row column, ¬(row = 0 ↔ column = 0) → ∀ point,
          point (0 : SpatialIndex) = 0 → matrix point row column = 0) ∧
        (∀ point, densityLower ≤ density point ∧ |density point| ≤ densityUpper) ∧
        (∀ first second, |density first - density second| ≤ densityLip * ‖first - second‖) ∧
        (∀ first second, |prescribedExtension first - prescribedExtension second| ≤
          prescribedLip * ‖first - second‖) := by
  let compact := closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  have hmetric (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ (chart.metricInCoordinates data) (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    (chart.metricInCoordinates_contDiffAt data (htarget hpoint.1)).contDiffWithinAt
  have hpositive (point : SpatialPoint) (hpoint : point ∈ compact) :
      (chart.metricInCoordinates data point).PosDef :=
    chart.metricInCoordinates_posDef data (htarget hpoint.1)
  obtain ⟨matrix, rawDensity, hagree, ellipticity, hellipticity, densityLower, hdensityLower,
    densityUpper, hdensityUpper, matrixBound, hmatrixBound, matrixLip, hmatrixLip,
    densityLip, hdensityLip, hsymmetric, hcoercive, hentries, hmatrixDistance,
    hmatrixMixed, hdensityMin, hdensityMax, hdensityDistance⟩ :=
    exists_compact_viscous_coefficient_extension_at 0 (0 : SpatialPoint) (by simp) radius hradius.le
      (chart.metricInCoordinates data) hmetric hpositive hface
  let density := evenExtension (0 : SpatialIndex) rawDensity
  have hdensityBounds := reflectedDensity_bounds 0 rawDensity densityLower densityUpper
    hdensityMin hdensityMax
  have hdensityDistance' := evenExtension_lipschitz 0 rawDensity densityLip hdensityLip hdensityDistance
  have hdensityContinuous : Continuous density := by
    have hlip : LipschitzWith (NNReal.mk densityLip hdensityLip) density := by
      apply LipschitzWith.of_dist_le_mul
      intro first second
      simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_mk, density] using
        hdensityDistance' first second
    exact hlip.continuous
  let coordinatePrescribed := prescribed ∘ chart.chart.symm
  have hprescribedC1 : ContDiffOn ℝ 1 coordinatePrescribed compact := by
    intro point hpoint
    exact (chart.scalar_contDiffAt_of_contMDiffAt_one prescribed (htarget hpoint.1)
      hprescribed.contMDiffAt).contDiffWithinAt
  have hcompact : IsCompact compact := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous)
  have hconvex : Convex ℝ compact := (convex_closedBall (0 : SpatialPoint) radius).inter
    ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj (0 : SpatialIndex)).toLinearMap)
  obtain ⟨prescribedLip, hprescribedLip⟩ :=
    hprescribedC1.exists_lipschitzOnWith one_ne_zero hconvex hcompact
  let prescribedExtension := coordinatePrescribed ∘ upperHalfBallProjection 0 (0 : SpatialPoint) radius hradius.le
  have hprescribedExtended : LipschitzWith prescribedLip prescribedExtension := by
    have h := hprescribedLip.comp
      ((upperHalfBallProjection_lipschitzWith 0 (0 : SpatialPoint) radius hradius.le).lipschitzOnWith (s := univ))
      (fun point _ => upperHalfBallProjection_mem 0 (0 : SpatialPoint) (by simp) radius hradius.le point)
    simpa only [mul_one, prescribedExtension, Function.comp_def] using lipschitzOnWith_univ.mp h
  have hmatrixPositive (point : SpatialPoint) (hpoint : 0 ≤ point (0 : SpatialIndex)) :
      (matrix point).PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · exact Matrix.isSymmetric_toEuclideanLin_iff.mp (hsymmetric point hpoint)
    · intro vector hvector
      let euclidean : SpatialPoint := WithLp.toLp 2 vector
      have hnonzero : euclidean ≠ 0 := by
        intro hzero
        apply hvector
        funext index
        exact congrArg (fun value : SpatialPoint => value index) hzero
      have hstrict : 0 < inner ℝ euclidean (Elliptic.matrixCLM (matrix point) euclidean) := by
        simpa only [real_inner_comm] using
          (mul_pos hellipticity (sq_pos_of_pos (norm_pos_iff.mpr hnonzero))).trans_le
            (hcoercive point hpoint euclidean)
      rw [Elliptic.matrixCLM, Matrix.inner_toEuclideanCLM] at hstrict
      change 0 < vector ⬝ᵥ (matrix point *ᵥ vector) at hstrict
      simpa only [star_trivial] using hstrict
  refine ⟨matrix, density, prescribedExtension, ?_, hdensityContinuous,
    hprescribedExtended.continuous, ellipticity, hellipticity, densityLower, hdensityLower,
    densityUpper, hdensityUpper, matrixBound, hmatrixBound, matrixLip, hmatrixLip,
    densityLip, hdensityLip, prescribedLip, prescribedLip.coe_nonneg,
    hmatrixPositive, ?_, hentries, hmatrixDistance, hmatrixMixed,
    hdensityBounds, hdensityDistance', ?_⟩
  · intro point hpoint
    have hproject := upperHalfBallProjection_eq_self 0 (0 : SpatialPoint) radius hradius.le hpoint
    refine ⟨(hagree point hpoint).1, ?_, ?_⟩
    · change evenExtension 0 rawDensity point = _
      rw [evenExtension, signedExtension_of_nonneg 0 1 rawDensity hpoint.2]
      exact (hagree point hpoint).2
    · change coordinatePrescribed (upperHalfBallProjection 0 (0 : SpatialPoint) radius hradius.le point) =
        coordinatePrescribed point
      rw [hproject]
  · intro point hpoint vector
    simpa only [real_inner_comm] using hcoercive point hpoint vector
  · intro first second
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hprescribedExtended.dist_le_mul first second

end

end JSPPenrose
