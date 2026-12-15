module

public import JSPPenrose.ViscousJangCoefficientExtension
public import JSPPenrose.BoundaryScalarBootstrapData
public import JSPPenrose.IntrinsicProfileFiniteSource
public import JSPPenrose.BoundedL2Multiplier

/-!
C1 prescribed data supply the actual upper coefficient and bounded forcing fields.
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

local instance profileBoundaryMeasurableSpace : MeasurableSpace M := borel M
local instance profileBoundaryBorelSpace : BorelSpace M := ⟨rfl⟩

omit [T2Space M] in
theorem BoundaryScalarPatch.exists_C1_profile_boundary_coefficients
    {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    (radius : ℝ) (hradius : 0 < radius) (hpatch : radius < patch.radius)
    (prescribed : M → ℝ) (hprescribed : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed) :
    ∃ matrix : TensorField, ∃ density prescribedExtension : SpatialPoint → ℝ,
      (∀ point ∈ closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
        matrix point = (patch.regularityMetric point)⁻¹ ∧
        density point = Real.sqrt (patch.regularityMetric point).det ∧
        prescribedExtension point = prescribed (patch.coordinates.parametrization point)) ∧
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
  let compact := closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  obtain ⟨hmetric, hpositive⟩ := patch.regularityMetric_smooth_and_positive hpatch.le
  have hmixed (row column : SpatialIndex) (hparity : ¬(row = 0 ↔ column = 0))
      (point : SpatialPoint) (hpoint : point ∈ closedBall patch.base radius)
      (hzero : point (0 : SpatialIndex) = 0) : (patch.regularityMetric point)⁻¹ row column = 0 := by
    let middle := (radius + patch.radius) / 2
    have hmiddle : middle < patch.radius := by dsimp only [middle]; linarith
    have hlarger : radius < middle := by dsimp only [middle]; linarith
    have hentry := patch.regularityPrincipal_mixed_zero hmiddle column row
      (fun h => hparity h.symm) point (closedBall_subset_ball hlarger hpoint) hzero
    change Real.sqrt (patch.regularityMetric point).det *
      (patch.regularityMetric point)⁻¹ row column = 0 at hentry
    have hpositiveAt := hpositive point ⟨hpoint, by change 0 ≤ point (0 : SpatialIndex); rw [hzero]⟩
    exact (mul_eq_zero.mp hentry).resolve_left (Real.sqrt_pos.mpr hpositiveAt.det_pos).ne'
  obtain ⟨matrix, rawDensity, hagree, ellipticity, hellipticity, densityLower, hdensityLower,
    densityUpper, hdensityUpper, matrixBound, hmatrixBound, matrixLip, hmatrixLip,
    densityLip, hdensityLip, hsymmetric, hcoercive, hentries, hmatrixDistance,
    hmatrixMixed, hdensityMin, hdensityMax, hdensityDistance⟩ :=
    exists_compact_viscous_coefficient_extension_at 0 patch.base patch.base_normal radius hradius.le
      patch.regularityMetric hmetric hpositive hmixed
  let density := evenExtension (0 : SpatialIndex) rawDensity
  have hdensityBounds := reflectedDensity_bounds 0 rawDensity densityLower densityUpper
    hdensityMin hdensityMax
  have hdensityDistance' := evenExtension_lipschitz 0 rawDensity densityLip hdensityLip hdensityDistance
  have hdensityContinuous : Continuous density := by
    have hlip : LipschitzWith (NNReal.mk densityLip hdensityLip) density := by
      apply LipschitzWith.of_dist_le_mul
      intro first second
      simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, density, NNReal.coe_mk] using
        hdensityDistance' first second
    exact hlip.continuous
  let coordinatePrescribed := prescribed ∘ patch.coordinates.parametrization
  have hprescribedC1 : ContDiffOn ℝ 1 coordinatePrescribed compact := by
    intro point hpoint
    exact ((patch.scalar_contDiffWithinAt_of_contMDiff (by norm_num) prescribed hprescribed
      ⟨closedBall_subset_ball hpatch hpoint.1, hpoint.2⟩).of_le (by simp)).mono inter_subset_right
  have hcompact : IsCompact compact := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous)
  have hconvex : Convex ℝ compact := (convex_closedBall patch.base radius).inter
    ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj (0 : SpatialIndex)).toLinearMap)
  obtain ⟨prescribedLip, hprescribedLip⟩ :=
    hprescribedC1.exists_lipschitzOnWith one_ne_zero hconvex hcompact
  let prescribedExtension := coordinatePrescribed ∘ upperHalfBallProjection 0 patch.base radius hradius.le
  have hprescribedExtended : LipschitzWith prescribedLip prescribedExtension := by
    have h := hprescribedLip.comp
      ((upperHalfBallProjection_lipschitzWith 0 patch.base radius hradius.le).lipschitzOnWith (s := univ))
      (fun point _ => upperHalfBallProjection_mem 0 patch.base patch.base_normal radius hradius.le point)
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
    have hproject := upperHalfBallProjection_eq_self 0 patch.base radius hradius.le hpoint
    refine ⟨(hagree point hpoint).1, ?_, ?_⟩
    · change evenExtension 0 rawDensity point = _
      rw [evenExtension, signedExtension_of_nonneg 0 1 rawDensity hpoint.2]
      exact (hagree point hpoint).2
    · change coordinatePrescribed (upperHalfBallProjection 0 patch.base radius hradius.le point) =
        coordinatePrescribed point
      rw [hproject]
  · intro point hpoint vector
    simpa only [real_inner_comm] using hcoercive point hpoint vector
  · intro first second
    simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hprescribedExtended.dist_le_mul first second

theorem ManifoldMixedGraph.IntrinsicH1.exists_bounded_boundary_profileWithin_forcing
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (prescribedRegion : Set M) (hprescribedRegion : UniqueMDiffOn (𝓡∂ 3) prescribedRegion)
    (hinside : closure domain ⊆ prescribedRegion)
    (patch : BoundaryScalarPatch data) (radius : ℝ)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse patch.coordinates.parametrization
      (openUpperHalfBall (0 : SpatialIndex) patch.base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse
      (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) ≤
        measureBound • data.volume)
    (density : SpatialPoint → ℝ) (hdensity : Continuous density)
    (densityUpper : ℝ) (hdensityUpper : 0 ≤ densityUpper)
    (hdensityBound : ∀ point, |density point| ≤ densityUpper)
    (hdensityEq : ∀ point ∈ openUpperHalfBall (0 : SpatialIndex) patch.base radius,
      density point = Real.sqrt (patch.regularityMetric point).det)
    (localGraph : ManifoldMixedGraph.IntrinsicH1 data domain hcompact →L[ℝ]
      H1amb (openUpperHalfBall (0 : SpatialIndex) patch.base radius))
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed prescribedRegion)
    (capillarity heightBound : ℝ) (_hheightBound : 0 ≤ heightBound) :
    ∃ sourceBound ≥ (0 : ℝ), ∀ function : ManifoldMixedGraph.IntrinsicH1 data domain hcompact,
      (∀ᵐ point ∂volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius),
        |localGraph function 0 point| ≤ heightBound) →
      ∃ forcing : L2D (openUpperHalfBall (0 : SpatialIndex) patch.base radius),
        (forcing : SpatialPoint → ℝ) =ᵐ[volume.restrict
          (openUpperHalfBall (0 : SpatialIndex) patch.base radius)]
          (fun point => Real.sqrt (patch.regularityMetric point).det *
            (ManifoldMixedGraph.IntrinsicH1.profileSourceWithin data hcompact prescribedRegion hprescribedRegion hinside scale hscale prescribed hprescribed
                function (patch.coordinates.parametrization point) - capillarity * localGraph function 0 point)) ∧
        ∀ᵐ point ∂volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius),
          |forcing point| ≤ densityUpper * (sourceBound + |capillarity| * heightBound) := by
  let region := openUpperHalfBall (0 : SpatialIndex) patch.base radius
  have hregion : MeasurableSet region := (isOpen_openUpperHalfBall 0 patch.base radius).measurableSet
  obtain ⟨sourceBound, hsourceBound, hsource⟩ :=
    ManifoldMixedGraph.IntrinsicH1.exists_profileSourceWithin_ae_bound
      data hcompact prescribedRegion hprescribedRegion hinside scale hscale prescribed hprescribed
  refine ⟨sourceBound, hsourceBound, ?_⟩
  intro function hheight
  let source := ManifoldMixedGraph.IntrinsicH1.profileSourceWithin
    data hcompact prescribedRegion hprescribedRegion hinside scale hscale prescribed hprescribed function
  let pulled := ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination source
  let forcing := BoundedL2Multiplier.scalar density hdensity.aestronglyMeasurable densityUpper
    (Eventually.of_forall fun point => by simpa only [Real.norm_eq_abs] using hdensityBound point)
    (pulled - capillarity • localGraph function 0)
  have hpulled := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination source
  have hquasi : QuasiMeasurePreserving inverse (volume.restrict region) data.volume :=
    ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
  have hforcing : (forcing : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      (fun point => Real.sqrt (patch.regularityMetric point).det *
        (source (patch.coordinates.parametrization point) - capillarity * localGraph function 0 point)) := by
    filter_upwards [BoundedL2Multiplier.scalar_ae density hdensity.aestronglyMeasurable densityUpper
        (Eventually.of_forall fun point => by simpa only [Real.norm_eq_abs] using hdensityBound point)
        (pulled - capillarity • localGraph function 0),
      Lp.coeFn_sub pulled (capillarity • localGraph function 0),
      Lp.coeFn_smul capillarity (localGraph function 0), hpulled,
      ae_restrict_mem hregion] with point hproduct hsub hsmul hpull hpoint
    rw [hproduct, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul,
      hpull, hinverseEq hpoint, hdensityEq point hpoint]
  refine ⟨forcing, hforcing, ?_⟩
  filter_upwards [hforcing, hquasi.ae (hsource function), hheight, ae_restrict_mem hregion]
    with point hvalue hsourceAt hheightAt hpoint
  rw [hvalue, abs_mul]
  have hsourceAt' : |source (patch.coordinates.parametrization point)| ≤ sourceBound := by
    change |source (inverse point)| ≤ sourceBound at hsourceAt
    rwa [hinverseEq hpoint] at hsourceAt
  have hweight : |Real.sqrt (patch.regularityMetric point).det| ≤ densityUpper := by
    rw [← hdensityEq point hpoint]
    exact hdensityBound point
  apply mul_le_mul hweight _ (abs_nonneg _) hdensityUpper
  exact (abs_sub _ _).trans (add_le_add hsourceAt'
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hheightAt (abs_nonneg capillarity)))

end

end JSPPenrose
