module

public import JSPPenrose.BoundaryScalarWeakForm
public import JSPPenrose.NeumannWeakGradientAtCenter
public import JSPPenrose.ReflectedCoefficientRegularity
public import EllipticPdes.Regularity.Local.InteriorH2Lip

/-!
Reflected weak solutions of the scalar equation. The coefficient, Sobolev
membership, and source hypotheses are explicit. The half-space weak equation
in the intrinsic application is derived from the original classical PDE and
homogeneous Neumann condition.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold NNReal ENNReal

namespace JSPPenrose.NeumannReflection

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

variable {dimension : ℕ}

theorem signedExtension_indicator_ball (normal : Fin dimension) (sign radius : ℝ)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (function : CoordinateSpace dimension → ℝ) :
    signedExtension normal sign ((Metric.ball base radius).indicator function) =
      (Metric.ball base radius).indicator (signedExtension normal sign function) := by
  funext point
  have hreflect : reflection normal point ∈ Metric.ball base radius ↔
      point ∈ Metric.ball base radius := by
    simp only [Metric.mem_ball, reflection_dist_center normal base hbase]
  by_cases hpoint : point ∈ Metric.ball base radius
  · have hreflection := hreflect.mpr hpoint
    by_cases hnonnegative : 0 ≤ point normal
    · simp [signedExtension, hpoint, hnonnegative]
    · simp [signedExtension, hpoint, hreflection, hnonnegative]
  · have hreflection := mt hreflect.mp hpoint
    by_cases hnonnegative : 0 ≤ point normal
    · simp [signedExtension, hpoint, hnonnegative]
    · simp [signedExtension, hpoint, hreflection, hnonnegative]

/-- The reflected principal coefficient, with no lower-order terms. -/
def reflectedFullOp (normal : Fin dimension)
    (matrix : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ)
    (ellipticity bound lipschitz : ℝ)
    (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound) (hlipschitz : 0 ≤ lipschitz)
    (hentries : ∀ point, 0 ≤ point normal → ∀ row column, |matrix point row column| ≤ bound)
    (helliptic : ∀ point, 0 ≤ point normal → ∀ vector : Fin dimension → ℝ,
      ellipticity * ∑ row, vector row ^ 2 ≤
        ∑ row, ∑ column, matrix point row column * vector row * vector column)
    (hregular : ∀ row column, ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |matrix first row column - matrix second row column| ≤ lipschitz * ‖first - second‖)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point, point normal = 0 → matrix point row column = 0) :
    FullEllipticOp dimension where
  a := reflectedMatrix normal matrix
  lam := ellipticity
  Λ := bound
  lam_pos := hellipticity
  Λ_nonneg := hbound
  measurable row column :=
    (reflectedMatrix_entry_lipschitzWith normal matrix lipschitz hlipschitz
      hregular hmixed row column).continuous.measurable
  bdd row column := Eventually.of_forall fun point =>
    reflectedMatrix_abs_le normal matrix bound hentries point row column
  elliptic := Eventually.of_forall fun point =>
    reflectedMatrix_elliptic normal matrix ellipticity helliptic point
  b := fun _ _ => 0
  c := fun _ => 0
  Bsup := 0
  Csup := 0
  Bsup_nonneg := le_rfl
  Csup_nonneg := le_rfl
  b_meas := fun _ => measurable_const
  c_meas := measurable_const
  b_bdd := fun _ => Eventually.of_forall fun _ => by simp
  c_bdd := Eventually.of_forall fun _ => by simp

def reflectedFullOp_isLipCoeff (normal : Fin dimension)
    (matrix : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ)
    (ellipticity bound lipschitz : ℝ)
    (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound) (hlipschitz : 0 ≤ lipschitz)
    (hentries : ∀ point, 0 ≤ point normal → ∀ row column, |matrix point row column| ≤ bound)
    (helliptic : ∀ point, 0 ≤ point normal → ∀ vector : Fin dimension → ℝ,
      ellipticity * ∑ row, vector row ^ 2 ≤
        ∑ row, ∑ column, matrix point row column * vector row * vector column)
    (hregular : ∀ row column, ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      |matrix first row column - matrix second row column| ≤ lipschitz * ‖first - second‖)
    (hmixed : ∀ row column, ¬(row = normal ↔ column = normal) →
      ∀ point, point normal = 0 → matrix point row column = 0) :
    IsLipCoeff (reflectedFullOp normal matrix ellipticity bound lipschitz hellipticity
      hbound hlipschitz hentries helliptic hregular hmixed).toEllipticCoeff := by
  refine ⟨lipschitz, hlipschitz, ?_⟩
  intro row column first second
  exact reflectedMatrix_entry_lipschitz normal matrix lipschitz hlipschitz hregular hmixed
    row column first second

theorem memLp_signedExtension_on_ball (normal : Fin dimension) (sign radius : ℝ)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    {function : CoordinateSpace dimension → ℝ}
    (hfunction : MemLp function 2
      (volume.restrict (Metric.ball base radius ∩ upperHalfSpace normal))) :
    MemLp (signedExtension normal sign function) 2
      (volume.restrict (Metric.ball base radius)) := by
  let region : Set (CoordinateSpace dimension) := Metric.ball base radius
  have hregion : MeasurableSet region := Metric.isOpen_ball.measurableSet
  have hupper : MeasurableSet (upperHalfSpace normal) := measurableSet_upperHalfSpace normal
  have hlower : MeasurableSet (lowerHalfSpace normal) := measurableSet_lowerHalfSpace normal
  have hleft : MemLp ((upperHalfSpace normal).indicator function) 2 (volume.restrict region) := by
    apply (memLp_indicator_iff_restrict (hupper.nullMeasurableSet.mono Measure.restrict_le_self)).mpr
    simpa only [Measure.restrict_restrict hupper, Set.inter_comm] using hfunction
  have hreflection : MeasurePreserving (reflection normal)
      (volume.restrict (region ∩ lowerHalfSpace normal))
      (volume.restrict (region ∩ upperHalfSpace normal)) := by
    have hpreimage : reflection normal ⁻¹' (region ∩ upperHalfSpace normal) =
        region ∩ lowerHalfSpace normal := by
      ext point
      simp only [Set.mem_preimage, Set.mem_inter_iff, region, Metric.mem_ball,
        reflection_dist_center normal base hbase, upperHalfSpace, lowerHalfSpace,
        Set.mem_ofPred_eq, reflection_apply_normal, neg_pos]
    simpa only [hpreimage] using
      (reflection normal).measurePreserving.restrict_preimage_emb
        (reflection normal).toHomeomorph.measurableEmbedding (region ∩ upperHalfSpace normal)
  have hright : MemLp ((lowerHalfSpace normal).indicator
      (fun point => sign * function (reflection normal point))) 2 (volume.restrict region) := by
    apply (memLp_indicator_iff_restrict (hlower.nullMeasurableSet.mono Measure.restrict_le_self)).mpr
    have h := (hfunction.comp_measurePreserving hreflection).const_mul sign
    simpa only [Measure.restrict_restrict hlower, Set.inter_comm, Function.comp_apply] using h
  have hequal : signedExtension normal sign function =ᵐ[volume.restrict region]
      fun point => (upperHalfSpace normal).indicator function point +
        (lowerHalfSpace normal).indicator
          (fun other => sign * function (reflection normal other)) point :=
    ae_restrict_of_ae (signedExtension_ae_eq normal sign function)
  exact MemLp.ae_eq hequal.symm
    (hleft.add hright)

theorem flux_integrableOn_halfBall_of_reflected_L2 (normal : Fin dimension) (radius : ℝ)
    (base : CoordinateSpace dimension) (_hbase : base normal = 0)
    (matrix : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ)
    (gradient : Fin dimension → CoordinateSpace dimension → ℝ)
    (operator : FullEllipticOp dimension) (hprincipal : operator.a = reflectedMatrix normal matrix)
    (hgradient : ∀ index, MemLp (gradientExtension normal gradient index) 2
      (volume.restrict (Metric.ball base radius)))
    (column : Fin dimension) :
    IntegrableOn (fun point => ∑ row, matrix point row column * gradient row point)
      (Metric.ball base radius ∩ upperHalfSpace normal) volume := by
  let region : Set (CoordinateSpace dimension) := Metric.ball base radius
  let : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall base radius).measure_lt_top⟩
  have hproduct (row : Fin dimension) :
      MemLp (fun point => operator.a point row column * gradientExtension normal gradient row point)
        2 (volume.restrict region) := by
    have hcoefficient : MemLp (fun point => operator.a point row column) ∞ (volume.restrict region) :=
      memLp_top_of_bound (operator.measurable row column).aestronglyMeasurable
        operator.Λ ((ae_restrict_of_ae (operator.bdd row column)).mono fun point hpoint => by
          simpa only [Real.norm_eq_abs] using hpoint)
    exact hcoefficient.mul (hgradient row)
  have hsum := memLp_finsetSum Finset.univ (fun row _ => hproduct row)
  have hintegrable : Integrable
      (fun point => ∑ row, operator.a point row column * gradientExtension normal gradient row point)
      (volume.restrict region) :=
    memLp_one_iff_integrable.mp (hsum.mono_exponent (by norm_num))
  have hrestricted := hintegrable.restrict (s := upperHalfSpace normal)
  have hrestricted' : IntegrableOn
      (fun point => ∑ row, operator.a point row column * gradientExtension normal gradient row point)
      (region ∩ upperHalfSpace normal) volume := by
    change Integrable
      (fun point => ∑ row, operator.a point row column * gradientExtension normal gradient row point)
      (volume.restrict (region ∩ upperHalfSpace normal))
    simpa only [Measure.restrict_restrict (measurableSet_upperHalfSpace normal), Set.inter_comm] using hrestricted
  apply hrestricted'.congr_fun _ (Metric.isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal))
  intro point hpoint
  simp only [hprincipal, reflectedMatrix, gradientExtension,
    signedExtension_of_nonneg normal _ _ hpoint.2.le]

theorem source_integrableOn_halfBall_of_reflected_L2 (normal : Fin dimension) (radius : ℝ)
    (base : CoordinateSpace dimension) (_hbase : base normal = 0)
    {source : CoordinateSpace dimension → ℝ}
    (hsource : MemLp (evenExtension normal source) 2
      (volume.restrict (Metric.ball base radius))) :
    IntegrableOn source (Metric.ball base radius ∩ upperHalfSpace normal) volume := by
  let region : Set (CoordinateSpace dimension) := Metric.ball base radius
  let : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall base radius).measure_lt_top⟩
  have hintegrable : Integrable (evenExtension normal source) (volume.restrict region) :=
    memLp_one_iff_integrable.mp (hsource.mono_exponent (by norm_num))
  have hrestricted := hintegrable.restrict (s := upperHalfSpace normal)
  have hrestricted' : IntegrableOn (evenExtension normal source)
      (region ∩ upperHalfSpace normal) volume := by
    change Integrable (evenExtension normal source) (volume.restrict (region ∩ upperHalfSpace normal))
    simpa only [Measure.restrict_restrict (measurableSet_upperHalfSpace normal), Set.inter_comm] using hrestricted
  apply hrestricted'.congr_fun _ (Metric.isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal))
  intro point hpoint
  exact signedExtension_of_nonneg normal 1 source hpoint.2.le

theorem hasWeakGradOn_evenExtension_halfBall (normal : Fin dimension) (radius : ℝ)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    {function : CoordinateSpace dimension → ℝ}
    (hfunction : ContDiffOn ℝ 1 function
      (Metric.closedBall base radius ∩ {point | 0 ≤ point normal})) :
    HasWeakGradOn (Metric.ball base radius)
      (evenExtension normal function)
      (gradientExtension normal (fun index => partialD index function)) := by
  intro test htest hsupport hsubset index
  have hidentity := (integral_evenExtension_test_of_contDiffOn_centeredHalfBall normal index radius base hbase
    hfunction (htest.of_le (by simp)) hsupport hsubset).2.2
  have hleft : (∫ point in Metric.ball base radius,
      evenExtension normal function point * partialD index test point) =
      ∫ point, evenExtension normal function point * partialD index test point := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro point hpoint
    have hnot : point ∉ tsupport test := fun h => hpoint (hsubset h)
    change evenExtension normal function point *
      (fderiv ℝ test point (EuclideanSpace.single index 1)) = 0
    rw [fderiv_of_notMem_tsupport ℝ hnot]
    simp
  have hright : (∫ point in Metric.ball base radius,
      gradientExtension normal (fun coordinate => partialD coordinate function) index point * test point) =
      ∫ point, gradientExtension normal
        (fun coordinate => partialD coordinate function) index point * test point := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro point hpoint
    rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (hsubset h)), mul_zero]
  rw [hleft, hright]
  have hpartialEqual : (fun coordinate => partialD coordinate function) =
      (fun coordinate => partialDerivative coordinate function) := rfl
  rw [hpartialEqual]
  change (∫ point, evenExtension normal function point * partialDerivative index test point) = _
  simpa only [neg_neg] using (congrArg Neg.neg hidentity).symm

/-- A local half-space residual gives a reflected local weak solution.
All integrability needed to separate the residual into its terms is explicit. -/
theorem localWeakSol_reflected_of_residual (normal : Fin dimension) (radius : ℝ)
    (base : CoordinateSpace dimension) (hbase : base normal = 0)
    (matrix : CoordinateSpace dimension → Fin dimension → Fin dimension → ℝ)
    (gradient : Fin dimension → CoordinateSpace dimension → ℝ)
    (function source : CoordinateSpace dimension → ℝ)
    (operator : FullEllipticOp dimension)
    (hprincipal : operator.a = reflectedMatrix normal matrix)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (hgradient : ∀ index, MemLp (gradientExtension normal gradient index) 2
      (volume.restrict (Metric.ball base radius)))
    (hflux : ∀ column, IntegrableOn (fun point => ∑ row, matrix point row column * gradient row point)
      (Metric.ball base radius ∩ upperHalfSpace normal) volume)
    (hsource : IntegrableOn source
      (Metric.ball base radius ∩ upperHalfSpace normal) volume)
    (hresidual : ∀ test : CoordinateSpace dimension → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
      tsupport test ⊆ Metric.ball base radius →
      (∫ point in upperHalfSpace normal,
        (∑ column, (∑ row, matrix point row column * gradient row point) * partialD column test point) -
          source point * test point) = 0) :
    LocalWeakSol (Metric.ball base radius)
      operator.a operator.b operator.c (evenExtension normal source)
      (evenExtension normal function) (gradientExtension normal gradient) := by
  let region : Set (CoordinateSpace dimension) := Metric.ball base radius
  let flux : Fin dimension → CoordinateSpace dimension → ℝ :=
    fun column point => ∑ row, matrix point row column * gradient row point
  let localizedFlux : Fin dimension → CoordinateSpace dimension → ℝ :=
    fun column => region.indicator (flux column)
  let localizedSource : CoordinateSpace dimension → ℝ := region.indicator source
  have hregion : MeasurableSet region := Metric.isOpen_ball.measurableSet
  have hlocalizedFlux (column : Fin dimension) :
      IntegrableOn (localizedFlux column) (upperHalfSpace normal) volume := by
    apply (integrableOn_indicator_iff hregion.nullMeasurableSet).mpr
    exact hflux column
  have hlocalizedSource : IntegrableOn localizedSource (upperHalfSpace normal) volume :=
    (integrableOn_indicator_iff hregion.nullMeasurableSet).mpr hsource
  have hneumann : ∀ test : CoordinateSpace dimension → ℝ, IsTest region test →
      (∑ column, ∫ point in upperHalfSpace normal,
        localizedFlux column point * partialDerivative column test point) =
        ∫ point in upperHalfSpace normal, localizedSource point * test point := by
    intro test htest
    have htestDerivative (column : Fin dimension) : Continuous (partialDerivative column test) :=
      (htest.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have htestDerivativeSupport (column : Fin dimension) : HasCompactSupport (partialDerivative column test) :=
      htest.2.1.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single column 1)
    have hterms (column : Fin dimension) : IntegrableOn
        (fun point => localizedFlux column point * partialDerivative column test point)
        (upperHalfSpace normal) volume :=
      integrable_mul_test (hlocalizedFlux column) (htestDerivative column) (htestDerivativeSupport column)
    have hsourceTerm : IntegrableOn (fun point => localizedSource point * test point)
        (upperHalfSpace normal) volume :=
      integrable_mul_test hlocalizedSource htest.1.continuous htest.2.1
    have hdefectEqual (point : CoordinateSpace dimension) :
        (∑ column, localizedFlux column point * partialDerivative column test point) -
          localizedSource point * test point =
        (∑ column, flux column point * partialD column test point) - source point * test point := by
      by_cases hpoint : point ∈ region
      · simp only [localizedFlux, localizedSource, Set.indicator_of_mem hpoint]
        rfl
      · have hnot : point ∉ tsupport test := fun h => hpoint (htest.2.2 h)
        have htestZero : test point = 0 := image_eq_zero_of_notMem_tsupport hnot
        have hderivativeZero (column : Fin dimension) : partialD column test point = 0 := by
          unfold partialD
          rw [fderiv_of_notMem_tsupport ℝ hnot]
          simp
        have hderivativeZero' (column : Fin dimension) : partialDerivative column test point = 0 :=
          hderivativeZero column
        simp only [hderivativeZero, hderivativeZero', htestZero, mul_zero,
          Finset.sum_const_zero, sub_self]
    have hzero : (∫ point in upperHalfSpace normal,
        (∑ column, localizedFlux column point * partialDerivative column test point) -
          localizedSource point * test point) = 0 := by
      rw [show (fun point => (∑ column, localizedFlux column point * partialDerivative column test point) -
          localizedSource point * test point) =
        (fun point => (∑ column, flux column point * partialD column test point) - source point * test point) from
          funext hdefectEqual]
      exact hresidual test htest.1 htest.2.1 htest.2.2
    rw [integral_sub (integrable_finsetSum _ (fun column _ => hterms column)) hsourceTerm,
      integral_finsetSum _ (fun column _ => hterms column)] at hzero
    exact sub_eq_zero.mp hzero
  intro test htest hsupport hsubset
  have hweak := neumann_flux_weakForm_reflection normal
    (domain := region)
    (fun point hpoint => by
      simpa only [region, Metric.mem_ball, reflection_dist_center normal base hbase] using hpoint)
    localizedFlux localizedSource hlocalizedFlux hlocalizedSource hneumann test
    ⟨htest, hsupport, hsubset⟩
  have hfluxIdentity (column : Fin dimension) :
      signedExtension normal (reflectionSign normal column) (localizedFlux column) =
      region.indicator (fun point => ∑ row, operator.a point row column *
        gradientExtension normal gradient row point) := by
    change signedExtension normal (reflectionSign normal column) (region.indicator (flux column)) = _
    rw [signedExtension_indicator_ball normal (reflectionSign normal column) radius base hbase, hprincipal]
    congr 1
    funext point
    exact (reflectedMatrix_mul_gradient normal matrix gradient point column).symm
  have hsourceIdentity : evenExtension normal localizedSource =
      region.indicator (evenExtension normal source) :=
    signedExtension_indicator_ball normal 1 radius base hbase source
  have hterm (row column : Fin dimension) : IntegrableOn
      (fun point => operator.a point row column * gradientExtension normal gradient row point *
        partialD column test point) region volume := by
    have hproduct : MemLp
        (fun point => operator.a point row column * gradientExtension normal gradient row point) 2
        (volume.restrict region) := by
      have hcoeff : MemLp (fun point => operator.a point row column) ∞ (volume.restrict region) :=
        memLp_top_of_bound ((operator.measurable row column).aestronglyMeasurable)
          operator.Λ ((ae_restrict_of_ae (operator.bdd row column)).mono fun point hpoint => by
            simpa only [Real.norm_eq_abs] using hpoint)
      exact hcoeff.mul (hgradient row)
    have hpartial : MemLp (partialD column test) 2 (volume.restrict region) :=
      (((htest.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hsupport.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single column 1))).restrict region
    exact hproduct.integrable_mul hpartial
  have hfluxIntegrals (column : Fin dimension) :
      (∫ point, signedExtension normal (reflectionSign normal column)
        (localizedFlux column) point * partialDerivative column test point) =
      ∑ row, ∫ point in region, operator.a point row column *
        gradientExtension normal gradient row point * partialD column test point := by
    rw [hfluxIdentity]
    have hproductEqual :
        (fun point => region.indicator
          (fun other => ∑ row, operator.a other row column * gradientExtension normal gradient row other)
            point * partialDerivative column test point) =
        region.indicator (fun point => (∑ row, operator.a point row column *
          gradientExtension normal gradient row point) * partialD column test point) := by
      funext point
      by_cases hpoint : point ∈ region <;> simp [hpoint, partialDerivative, partialD]
    rw [hproductEqual, integral_indicator hregion]
    simp_rw [Finset.sum_mul]
    exact integral_finsetSum _ (fun row _ => hterm row column)
  have hsourceIntegral : (∫ point, evenExtension normal localizedSource point * test point) =
      ∫ point in region, evenExtension normal source point * test point := by
    rw [hsourceIdentity]
    have hproductEqual : (fun point => region.indicator (evenExtension normal source) point * test point) =
        region.indicator (fun point => evenExtension normal source point * test point) := by
      funext point
      by_cases hpoint : point ∈ region <;> simp [hpoint]
    rw [hproductEqual, integral_indicator hregion]
  simp_rw [hfluxIntegrals] at hweak
  rw [hsourceIntegral, Finset.sum_comm] at hweak
  simpa only [htransport, hzeroth, zero_mul, integral_zero, Finset.sum_const_zero, add_zero] using hweak

end JSPPenrose.NeumannReflection

namespace JSPPenrose.BoundaryPoint

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem scalarFlux_eq_transposed_principal (center : BoundaryPoint M)
    (data : SmoothInitialData M) (function : M → ℝ)
    (matrix : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    {point : SpatialPoint} (hpoint : 0 < point 0)
    (hequal : ∀ row column, matrix point row column =
      weightedInverseMetric (metricInBoundaryCoordinates center data) point column row)
    (column : SpatialIndex) :
    scalarFlux center data function point column =
      ∑ row, matrix point row column *
        partialD row (function ∘ (extChartAt (𝓡∂ 3) center.val).symm) point := by
  have hhalf : range (𝓡∂ 3) ∈ 𝓝 point := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    apply mem_of_superset
      ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous).mem_nhds hpoint)
    exact fun _ h => h.le
  simp only [scalarFlux, laplacianFluxVectorWithin, partialDerivativeWithin_eq hhalf]
  apply Finset.sum_congr rfl
  intro row _
  rw [hequal row column]
  rfl

theorem reflected_scalar_localWeakSol
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function source : M → ℝ) (radius : ℝ)
    (base : SpatialPoint) (hbase : base 0 = 0)
    (matrix : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (operator : FullEllipticOp 3)
    (hprincipal : operator.a = reflectedMatrix 0 matrix)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (hcoefficient : ∀ point ∈ Metric.ball base radius, 0 ≤ point 0 →
      ∀ row column, matrix point row column =
        weightedInverseMetric (metricInBoundaryCoordinates center data) point column row)
    (htarget : ∀ point ∈ Metric.ball base radius, 0 ≤ point 0 →
      point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (hfunction : ∀ point ∈ Metric.ball base radius, 0 ≤ point 0 →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function
        ((extChartAt (𝓡∂ 3) center.val).symm point))
    (hequation : ∀ point ∈ Metric.ball base radius, 0 < point 0 →
      -data.laplacian function ((extChartAt (𝓡∂ 3) center.val).symm point) =
        source ((extChartAt (𝓡∂ 3) center.val).symm point))
    (hneumann : ∀ point : BoundaryPoint M,
      point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source →
      (extChartAt (𝓡∂ 3) center.val) point.val ∈ Metric.ball base radius →
        mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = 0)
    (hgradient : ∀ index, MemLp
      (gradientExtension 0 (fun coordinate => partialD coordinate
        (function ∘ (extChartAt (𝓡∂ 3) center.val).symm)) index) 2
      (volume.restrict (Metric.ball base radius)))
    (hflux : ∀ column, IntegrableOn (fun point => scalarFlux center data function point column)
      (Metric.ball base radius ∩ upperHalfSpace 0) volume)
    (hsource : IntegrableOn (fun point =>
      Real.sqrt ((metricInBoundaryCoordinates center data point).det) *
        source ((extChartAt (𝓡∂ 3) center.val).symm point))
      (Metric.ball base radius ∩ upperHalfSpace 0) volume) :
    LocalWeakSol (Metric.ball base radius)
      operator.a operator.b operator.c
      (evenExtension 0 (fun point => Real.sqrt ((metricInBoundaryCoordinates center data point).det) *
        source ((extChartAt (𝓡∂ 3) center.val).symm point)))
      (evenExtension 0 (function ∘ (extChartAt (𝓡∂ 3) center.val).symm))
      (gradientExtension 0 (fun index => partialD index
        (function ∘ (extChartAt (𝓡∂ 3) center.val).symm))) := by
  let coordinate := function ∘ (extChartAt (𝓡∂ 3) center.val).symm
  let densitySource : SpatialPoint → ℝ := fun point =>
    Real.sqrt ((metricInBoundaryCoordinates center data point).det) *
      source ((extChartAt (𝓡∂ 3) center.val).symm point)
  have hfluxEqual (point : SpatialPoint) (hpoint : point ∈ Metric.ball base radius)
      (hpositive : 0 < point 0) (column : SpatialIndex) :
      scalarFlux center data function point column =
        ∑ row, matrix point row column * partialD row coordinate point :=
    scalarFlux_eq_transposed_principal center data function matrix hpositive
      (hcoefficient point hpoint hpositive.le) column
  apply localWeakSol_reflected_of_residual 0 radius base hbase matrix (fun index => partialD index coordinate)
    coordinate densitySource operator hprincipal htransport hzeroth hgradient
  · intro column
    apply (hflux column).congr_fun _
      (Metric.isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0))
    intro point hpoint
    exact hfluxEqual point hpoint.1 hpoint.2 column
  · exact hsource
  · intro test htest hsupport hsubset
    have hidentity := (integral_scalar_equation_test center data function source test
      (htest.of_le (by simp)) hsupport
      (fun point hpoint hnonnegative => htarget point (hsubset hpoint) hnonnegative)
      (fun point hpoint hnonnegative => hfunction point (hsubset hpoint) hnonnegative)
      (fun point hpoint hpositive => hequation point (hsubset hpoint) hpositive)
      (fun point hpointSource hpointSupport => hneumann point hpointSource (hsubset hpointSupport))).2
    have hequal (point : SpatialPoint) (hpositive : point ∈ upperHalfSpace (0 : SpatialIndex)) :
        (∑ i, JSPPenrose.partialDerivative i test point * scalarFlux center data function point i) -
          test point * densitySource point =
        (∑ column, (∑ row, matrix point row column * partialD row coordinate point) *
          partialD column test point) - densitySource point * test point := by
      by_cases hpoint : point ∈ tsupport test
      · have hfluxPoint (column : SpatialIndex) := hfluxEqual point (hsubset hpoint) hpositive column
        simp_rw [hfluxPoint]
        congr 1
        · apply Finset.sum_congr rfl
          intro column _
          exact mul_comm _ _
        · exact mul_comm _ _
      · have hzero : test point = 0 := image_eq_zero_of_notMem_tsupport hpoint
        have hpartialZero (index : SpatialIndex) : partialD index test point = 0 := by
          unfold partialD
          rw [fderiv_of_notMem_tsupport ℝ hpoint]
          simp
        change (∑ i, partialD i test point * scalarFlux center data function point i) -
          test point * densitySource point = _
        simp only [hpartialZero, hzero, zero_mul, mul_zero, Finset.sum_const_zero, sub_self]
    exact (setIntegral_congr_fun (measurableSet_upperHalfSpace 0) hequal).symm.trans hidentity

theorem reflected_scalar_isLocalWeakSolution
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function source : M → ℝ) (radius : ℝ)
    (base : SpatialPoint) (hbase : base 0 = 0)
    (matrix : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (operator : FullEllipticOp 3)
    (hprincipal : operator.a = reflectedMatrix 0 matrix)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (hcoefficient : ∀ point ∈ Metric.ball base radius, 0 ≤ point 0 →
      ∀ row column, matrix point row column =
        weightedInverseMetric (metricInBoundaryCoordinates center data) point column row)
    (htarget : ∀ point ∈ Metric.ball base radius, 0 ≤ point 0 →
      point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (hfunction : ∀ point ∈ Metric.ball base radius, 0 ≤ point 0 →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function
        ((extChartAt (𝓡∂ 3) center.val).symm point))
    (hcoordinate : ContDiffOn ℝ 1
      (function ∘ (extChartAt (𝓡∂ 3) center.val).symm)
      (Metric.closedBall base radius ∩ {point | 0 ≤ point 0}))
    (hequation : ∀ point ∈ Metric.ball base radius, 0 < point 0 →
      -data.laplacian function ((extChartAt (𝓡∂ 3) center.val).symm point) =
        source ((extChartAt (𝓡∂ 3) center.val).symm point))
    (hneumann : ∀ point : BoundaryPoint M,
      point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source →
      (extChartAt (𝓡∂ 3) center.val) point.val ∈ Metric.ball base radius →
        mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = 0)
    (hvalue : MemLp (evenExtension 0 (function ∘ (extChartAt (𝓡∂ 3) center.val).symm)) 2
      (volume.restrict (Metric.ball base radius)))
    (hgradient : ∀ index, MemLp
      (gradientExtension 0 (fun coordinate => partialD coordinate
        (function ∘ (extChartAt (𝓡∂ 3) center.val).symm)) index) 2
      (volume.restrict (Metric.ball base radius)))
    (hsource : MemLp (evenExtension 0 (fun point =>
      Real.sqrt ((metricInBoundaryCoordinates center data point).det) *
        source ((extChartAt (𝓡∂ 3) center.val).symm point))) 2
      (volume.restrict (Metric.ball base radius))) :
    IsLocalWeakSolution operator (Metric.ball base radius)
      (WithLp.toLp 2 (Fin.cons (hvalue.toLp _) fun index => (hgradient index).toLp _)
        : H1amb (Metric.ball base radius))
      (hsource.toLp _) := by
  apply isLocalWeakSolution_of_localWeakSol operator hvalue hgradient hsource
  · exact hasWeakGradOn_evenExtension_halfBall 0 radius base hbase hcoordinate
  · apply reflected_scalar_localWeakSol center data function source radius base hbase matrix operator
      hprincipal htransport hzeroth hcoefficient htarget hfunction hequation hneumann hgradient
    · intro column
      have h := flux_integrableOn_halfBall_of_reflected_L2 0 radius base hbase matrix
        (fun index => partialD index (function ∘ (extChartAt (𝓡∂ 3) center.val).symm))
        operator hprincipal hgradient column
      apply h.congr_fun _ (Metric.isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0))
      intro point hpoint
      exact (scalarFlux_eq_transposed_principal center data function matrix hpoint.2
        (hcoefficient point hpoint.1 hpoint.2.le) column).symm
    · exact source_integrableOn_halfBall_of_reflected_L2 0 radius base hbase hsource

end JSPPenrose.BoundaryPoint
