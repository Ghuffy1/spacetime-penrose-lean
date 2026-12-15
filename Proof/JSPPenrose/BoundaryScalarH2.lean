module

public import JSPPenrose.ShearedScalarWeakSolution
public import JSPPenrose.CompactCoordinateCover
public import JSPPenrose.EvenExtensionH1
public import EllipticPdes.Regularity.Local.InteriorH2Lip

/-!
The Lipschitz-coefficient interior H2 estimate applied to an actual
reflected scalar. On the upper open half-ball its weak second derivatives
agree with the classical second partials of the original coordinate scalar.
The elliptic operator and the estimate constant are fixed before the scalar.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem weakDerivativeOn_restrict_of_ae_eq
    {region openRegion : Set SpatialPoint} (hsubset : openRegion ⊆ region)
    {first second : L2D region} {function : SpatialPoint → ℝ} (index : SpatialIndex)
    (hfirst : (first : SpatialPoint → ℝ) =ᵐ[volume.restrict openRegion] function)
    (hderivative : HasWeakDerivOn region index first second) :
    HasWeakDerivAlong volume (EuclideanSpace.single index 1)
      openRegion function (second : SpatialPoint → ℝ) := by
    intro test htest hsupport htarget
    have htestRegion : tsupport test ⊆ region := htarget.trans hsubset
    have hpartialTarget : tsupport (partialD index test) ⊆ openRegion :=
      (tsupport_partialD_subset index test).trans htarget
    have hpartialRegion : tsupport (partialD index test) ⊆ region :=
      hpartialTarget.trans hsubset
    have hfirstIntegral : (∫ point in openRegion, function point * partialD index test point) =
        ∫ point in openRegion, first point * partialD index test point :=
      integral_congr_ae (hfirst.symm.mono fun point hequal => by
        change function point * partialD index test point = first point * partialD index test point
        rw [hequal])
    change (∫ point in openRegion, function point * partialD index test point) =
      -(∫ point in openRegion, second point * test point)
    rw [hfirstIntegral,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (hpartialTarget h)), mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (htarget h)), mul_zero])]
    have h := hderivative test htest hsupport htestRegion
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (hpartialRegion h)), mul_zero]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hpoint => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (htestRegion h)), mul_zero])] at h
    exact h

theorem weakDerivativeOn_ae_eq_partialD_on_open
    {region openRegion : Set SpatialPoint} (hregion : IsCompact region)
    (hopen : IsOpen openRegion) (hsubset : openRegion ⊆ region)
    {first second : L2D region} {function : SpatialPoint → ℝ} (index : SpatialIndex)
    (hfirst : (first : SpatialPoint → ℝ) =ᵐ[volume.restrict openRegion] function)
    (hderivative : HasWeakDerivOn region index first second)
    (hsmooth : ContDiffOn ℝ 1 function openRegion) :
    (second : SpatialPoint → ℝ) =ᵐ[volume.restrict openRegion] partialD index function := by
  let : IsFiniteMeasure (volume.restrict region) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hregion.measure_lt_top⟩
  have hsecondIntegrable : IntegrableOn (second : SpatialPoint → ℝ) openRegion volume :=
    (show IntegrableOn (second : SpatialPoint → ℝ) region volume from
      (Lp.memLp second).integrable (by norm_num)).mono_set hsubset
  have hclassicalContinuous : ContinuousOn (partialD index function) openRegion :=
    (hsmooth.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply continuousOn_const
  have hweak := weakDerivativeOn_restrict_of_ae_eq hsubset index hfirst hderivative
  have hclassical : HasWeakDerivAlong volume (EuclideanSpace.single index 1)
      openRegion function (partialD index function) := by
    intro test htest hsupport htarget
    exact setIntegral_mul_partialD_eq_neg hopen hsmooth htest hsupport htarget index
  exact hweak.ae_eq hopen hsecondIntegrable.locallyIntegrableOn
    (hclassicalContinuous.locallyIntegrableOn hopen.measurableSet) hclassical

namespace NeumannReflection

theorem reflected_value_gradient_memLp_of_contDiffOn_closedHalfBall
    (base : SpatialPoint) (hbase : base 0 = 0) (radius : ℝ) (hradius : 0 < radius)
    (function : SpatialPoint → ℝ)
    (hsmooth : ContDiffOn ℝ 1 function
      (closedBall base radius ∩ {point | 0 ≤ point 0})) :
    MemLp (evenExtension 0 function) 2 (volume.restrict (ball base radius)) ∧
      ∀ index, MemLp (gradientExtension 0 (fun coordinate => partialD coordinate function) index)
        2 (volume.restrict (ball base radius)) := by
  let compact : Set SpatialPoint := closedBall base radius ∩ {point | 0 ≤ point 0}
  let region : Set SpatialPoint := ball base radius ∩ upperHalfSpace (0 : SpatialIndex)
  have hcompact : IsCompact compact := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
  have hsubset : region ⊆ compact := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point 0
    have hpositive : 0 < point 0 := hpoint.2
    exact hpositive.le
  have hunique : UniqueDiffOn ℝ compact := by
    have hbaseRange : base ∈ range (𝓡∂ 3) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hbase.ge
    simpa only [compact, range_modelWithCornersEuclideanHalfSpace] using
      uniqueDiffOn_closedBall_inter_halfSpace hbaseRange hradius
  have hvalue := memLp_two_of_continuousOn_compact hregion hcompact hsubset hsmooth.continuousOn
  have hgradient (index : SpatialIndex) : MemLp (partialD index function) 2 (volume.restrict region) := by
    let derivative : SpatialPoint → ℝ := fun point =>
      fderivWithin ℝ function compact point (spatialDirection index)
    have hderivative : ContinuousOn derivative compact :=
      (hsmooth.continuousOn_fderivWithin hunique le_rfl).clm_apply continuousOn_const
    have hderivativeL2 := memLp_two_of_continuousOn_compact hregion hcompact hsubset hderivative
    have hequal : derivative =ᵐ[volume.restrict region] partialD index function := by
      filter_upwards [ae_restrict_mem hregion] with point hpoint
      have hhalf : {other : SpatialPoint | 0 ≤ other 0} ∈ 𝓝 point :=
        mem_of_superset ((isOpen_lt continuous_const
          (EuclideanSpace.proj (0 : SpatialIndex)).continuous).mem_nhds hpoint.2) (fun _ h => h.le)
      have hneighborhood : compact ∈ 𝓝 point :=
        inter_mem (closedBall_mem_nhds_of_mem hpoint.1) hhalf
      change fderivWithin ℝ function compact point (spatialDirection index) = _
      rw [fderivWithin_of_mem_nhds hneighborhood]
      rfl
    exact hderivativeL2.ae_eq hequal
  exact ⟨memLp_signedExtension_on_ball 0 1 radius base hbase hvalue,
    fun index => memLp_signedExtension_on_ball 0 (reflectionSign 0 index) radius base hbase (hgradient index)⟩

theorem exists_boundary_H2_of_reflected_localWeakSol
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (base : SpatialPoint) (hbase : base 0 = 0) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius) :
    ∃ constant ≥ (0 : ℝ), ∀ (function source : SpatialPoint → ℝ),
      ContDiffOn ℝ 1 function (closedBall base outerRadius ∩ {point | 0 ≤ point 0}) →
      ContDiffOn ℝ 2 function (ball base outerRadius ∩ upperHalfSpace (0 : SpatialIndex)) →
      MemLp source 2 (volume.restrict (ball base outerRadius ∩ upperHalfSpace (0 : SpatialIndex))) →
      LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
        (evenExtension 0 source) (evenExtension 0 function)
        (gradientExtension 0 (fun index => partialD index function)) →
      ∃ hvalue : MemLp (evenExtension 0 function) 2 (volume.restrict (ball base outerRadius)),
        ∃ hsource : MemLp (evenExtension 0 source) 2 (volume.restrict (ball base outerRadius)),
          ∀ i k : SpatialIndex, ∃ second : L2D (closedBall base radius),
            HasWeakDerivAlong volume (EuclideanSpace.single k 1) (ball base radius)
              (gradientExtension 0 (fun index => partialD index function) i)
              (second : SpatialPoint → ℝ) ∧
            ((second : SpatialPoint → ℝ) =ᵐ[volume.restrict
              (ball base radius ∩ upperHalfSpace (0 : SpatialIndex))] partialD k (partialD i function)) ∧
            ‖second‖ ≤ constant * (‖hsource.toLp (evenExtension 0 source)‖ +
              ‖hvalue.toLp (evenExtension 0 function)‖) := by
  have hclosed : closedBall base radius ⊆ ball base outerRadius := closedBall_subset_ball hradii
  obtain ⟨constant, hnonnegative, hestimate⟩ := interior_H2_estimate_W12_of_isLipCoeff
    (n := 2) operator isOpen_ball hoperator (isCompact_closedBall base radius) hclosed
  refine ⟨constant, hnonnegative, ?_⟩
  intro function source hsmooth htwo hsourceUpper hweak
  obtain ⟨hvalue, hgradient⟩ := reflected_value_gradient_memLp_of_contDiffOn_closedHalfBall
    base hbase outerRadius (hradius.trans hradii) function hsmooth
  have hsource := memLp_signedExtension_on_ball 0 1 outerRadius base hbase hsourceUpper
  let U : H1amb (ball base outerRadius) := WithLp.toLp 2
    (Fin.cons (hvalue.toLp (evenExtension 0 function)) fun i =>
      (hgradient i).toLp (gradientExtension 0 (fun index => partialD index function) i))
  have hsolution : IsLocalWeakSolution operator (ball base outerRadius) U
      (hsource.toLp (evenExtension 0 source)) :=
    isLocalWeakSolution_of_localWeakSol operator hvalue hgradient hsource
      (hasWeakGradOn_evenExtension_halfBall 0 outerRadius base hbase hsmooth) hweak
  refine ⟨hvalue, hsource, ?_⟩
  intro i k
  obtain ⟨second, hsecond, hnorm⟩ := hestimate U (hsource.toLp (evenExtension 0 source)) hsolution k i
  have hfirstIdentityFull :
      (restrictL2 (Ω := closedBall base radius)
        (extendL2 isOpen_ball.measurableSet (U i.succ)) : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball base radius)]
          gradientExtension 0 (fun index => partialD index function) i := by
    have hsubset : ball base radius ⊆ ball base outerRadius := ball_subset_ball hradii.le
    have hrestricted := ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall
      (coeFn_restrictL2 (Ω := closedBall base radius) (extendL2 isOpen_ball.measurableSet (U i.succ)))
    have hextended := ae_restrict_of_ae (μ := volume) (s := ball base radius)
      (coeFn_extendL2 isOpen_ball.measurableSet (U i.succ))
    have hcomponent : (U i.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
        gradientExtension 0 (fun index => partialD index function) i := by
      apply ae_restrict_of_ae_restrict_of_subset hsubset
      change ((Fin.cons (hvalue.toLp (evenExtension 0 function)) (fun i =>
        (hgradient i).toLp (gradientExtension 0 (fun index => partialD index function) i))
          : Fin (3 + 1) → L2D (ball base outerRadius)) i.succ
        : SpatialPoint → ℝ) =ᵐ[_] _
      rw [Fin.cons_succ]
      exact (hgradient i).coeFn_toLp
    filter_upwards [hrestricted, hextended, hcomponent, ae_restrict_mem isOpen_ball.measurableSet]
      with point hrestrict hextend hcomponent hpoint
    rw [hrestrict, hextend, Set.indicator_of_mem (hsubset hpoint), hcomponent]
  refine ⟨second, weakDerivativeOn_restrict_of_ae_eq ball_subset_closedBall k hfirstIdentityFull hsecond,
    ?_, ?_⟩
  · let openRegion : Set SpatialPoint := ball base radius ∩ upperHalfSpace (0 : SpatialIndex)
    have hopen : IsOpen openRegion := isOpen_ball.inter (isOpen_lt continuous_const
      (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
    have hopenSubset : openRegion ⊆ closedBall base radius := fun _ hpoint => ball_subset_closedBall hpoint.1
    have hopenOuter : openRegion ⊆ ball base outerRadius ∩ upperHalfSpace (0 : SpatialIndex) :=
      fun _ hpoint => ⟨hclosed (ball_subset_closedBall hpoint.1), hpoint.2⟩
    have hfirstIdentity :
        (restrictL2 (Ω := closedBall base radius)
          (extendL2 isOpen_ball.measurableSet (U i.succ)) : SpatialPoint → ℝ)
          =ᵐ[volume.restrict openRegion] partialD i function := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hfirstIdentityFull,
        ae_restrict_mem hopen.measurableSet] with point hidentity hpoint
      rw [hidentity]
      exact signedExtension_of_nonneg 0 (reflectionSign 0 i) (partialD i function) hpoint.2.le
    have hpartialSmooth : ContDiffOn ℝ 1 (partialD i function) openRegion :=
      (((htwo.mono hopenOuter).fderiv_of_isOpen hopen (by norm_num)).clm_apply contDiffOn_const)
    exact weakDerivativeOn_ae_eq_partialD_on_open (isCompact_closedBall base radius)
      hopen hopenSubset k hfirstIdentity hsecond hpartialSmooth
  · have hUzero : U 0 = hvalue.toLp (evenExtension 0 function) := rfl
    rwa [hUzero] at hnorm

theorem exists_uniform_boundary_H2_of_reflected_localWeakSol
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (base : SpatialPoint) (hbase : base 0 = 0) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (sourceConstant : ℝ) (hsourceConstant : 0 ≤ sourceConstant) :
    ∃ constant ≥ (0 : ℝ), ∀ (function source : SpatialPoint → ℝ) (bound : ℝ),
      0 ≤ bound →
      ContDiffOn ℝ 1 function (closedBall base outerRadius ∩ {point | 0 ≤ point 0}) →
      ContDiffOn ℝ 2 function (ball base outerRadius ∩ upperHalfSpace (0 : SpatialIndex)) →
      (∀ point ∈ ball base outerRadius, 0 ≤ point 0 → |function point| ≤ bound) →
      ∀ hsource : MemLp source 2
        (volume.restrict (ball base outerRadius ∩ upperHalfSpace (0 : SpatialIndex))),
      ‖hsource.toLp source‖ ≤ sourceConstant * (1 + bound) →
      LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
        (evenExtension 0 source) (evenExtension 0 function)
        (gradientExtension 0 (fun index => partialD index function)) →
      ∀ i k : SpatialIndex, ∃ second : L2D (closedBall base radius),
        HasWeakDerivAlong volume (EuclideanSpace.single k 1) (ball base radius)
          (gradientExtension 0 (fun index => partialD index function) i)
          (second : SpatialPoint → ℝ) ∧
        ((second : SpatialPoint → ℝ) =ᵐ[volume.restrict
          (ball base radius ∩ upperHalfSpace (0 : SpatialIndex))] partialD k (partialD i function)) ∧
        ‖second‖ ≤ constant * (1 + bound) := by
  obtain ⟨h2Constant, h2Nonnegative, h2Estimate⟩ :=
    exists_boundary_H2_of_reflected_localWeakSol operator hoperator base hbase hradius hradii
  let : IsFiniteMeasure (volume.restrict (ball base outerRadius)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall base outerRadius).measure_lt_top⟩
  let oneMem : MemLp (fun _ : SpatialPoint => (1 : ℝ)) 2
      (volume.restrict (ball base outerRadius)) := memLp_const 1
  let unitClass := oneMem.toLp (fun _ => 1)
  let constant := h2Constant * (2 * sourceConstant + ‖unitClass‖)
  refine ⟨constant, mul_nonneg h2Nonnegative (by positivity), ?_⟩
  intro function source bound hbound hsmooth htwo hvalueBound hsourceUpper hsourceUpperNorm hweak i k
  obtain ⟨hvalue, hsource, hsecond⟩ := h2Estimate function source hsmooth htwo hsourceUpper hweak
  obtain ⟨second, hderivative, hequal, hnorm⟩ := hsecond i k
  obtain ⟨hsourceReflected, hsourceSquared⟩ :=
    memLp_evenExtension_norm_sq_on_ball 0 outerRadius base hbase hsourceUpper
  have hsourceReflectedNorm : ‖hsource.toLp (evenExtension 0 source)‖ ≤
      2 * sourceConstant * (1 + bound) := by
    have hsq : ‖hsource.toLp (evenExtension 0 source)‖ ^ 2 = 2 * ‖hsourceUpper.toLp source‖ ^ 2 :=
      hsourceSquared
    have htwice : ‖hsource.toLp (evenExtension 0 source)‖ ≤ 2 * ‖hsourceUpper.toLp source‖ := by
      nlinarith [norm_nonneg (hsource.toLp (evenExtension 0 source)),
        norm_nonneg (hsourceUpper.toLp source), sq_nonneg ‖hsourceUpper.toLp source‖]
    exact htwice.trans (by nlinarith [hsourceUpperNorm])
  have hvalueReflectedNorm : ‖hvalue.toLp (evenExtension 0 function)‖ ≤ bound * ‖unitClass‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hvalue.coeFn_toLp, oneMem.coeFn_toLp,
      ae_restrict_mem isOpen_ball.measurableSet] with point hfunction hone hpoint
    rw [hfunction, hone]
    simp only [Real.norm_eq_abs, abs_one, mul_one]
    by_cases hnonnegative : 0 ≤ point 0
    · rw [evenExtension, signedExtension_of_nonneg 0 1 function hnonnegative]
      exact hvalueBound point hpoint hnonnegative
    · have hreflected : reflection (0 : SpatialIndex) point ∈ ball base outerRadius := by
        simpa only [Metric.mem_ball, reflection_dist_center 0 base hbase] using hpoint
      have hreflectedNonnegative : 0 ≤ (reflection (0 : SpatialIndex) point) 0 := by
        rw [reflection_apply_normal]
        exact neg_nonneg.mpr (le_of_not_ge hnonnegative)
      rw [evenExtension, signedExtension_of_neg 0 1 function (lt_of_not_ge hnonnegative), one_mul]
      exact hvalueBound _ hreflected hreflectedNonnegative
  refine ⟨second, hderivative, hequal, hnorm.trans ?_⟩
  calc
    _ ≤ h2Constant * (2 * sourceConstant * (1 + bound) + bound * ‖unitClass‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hsourceReflectedNorm hvalueReflectedNorm) h2Nonnegative
    _ ≤ h2Constant * ((2 * sourceConstant + ‖unitClass‖) * (1 + bound)) := by
      apply mul_le_mul_of_nonneg_left _ h2Nonnegative
      nlinarith [norm_nonneg unitClass]
    _ = constant * (1 + bound) := by dsimp [constant]; ring

end NeumannReflection

namespace BoundaryPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_boundary_H2_of_sheared_scalar_equation
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0
        (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hforward : ContDiffOn ℝ ∞ change change.source)
    (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hcoefficient : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3))
      (extChartAt (𝓡∂ 3) center.val).target)
    (base : SpatialPoint) (hbase : base 0 = 0) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (hregion : ∀ point ∈ ball base outerRadius, 0 ≤ point 0 → point ∈ change.source)
    (extension : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (hprincipal : operator.a = NeumannReflection.reflectedMatrix 0 extension)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (hextension : ∀ point ∈ ball base outerRadius, 0 ≤ point 0 → ∀ row column,
      extension point row column =
        weightedInverseMetric
          (BoundaryShear.pulledBackMetric 0
            (BoundaryShear.boundaryCoefficient 0
              (fun other => (metricInBoundaryCoordinates center data other)⁻¹))
            (metricInBoundaryCoordinates center data)) point column row)
    (sourceConstant : ℝ) (hsourceConstant : 0 ≤ sourceConstant) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
    let parametrization := shearParametrization center coefficient
    ∃ constant ≥ (0 : ℝ), ∀ (function source : M → ℝ) (bound : ℝ),
      0 ≤ bound →
      (∀ point ∈ ball base outerRadius, 0 ≤ point 0 →
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (parametrization point)) →
      ContDiffOn ℝ 1 (function ∘ parametrization)
        (closedBall base outerRadius ∩ {point | 0 ≤ point 0}) →
      (∀ point ∈ ball base outerRadius, 0 < point 0 →
        -data.laplacian function (parametrization point) = source (parametrization point)) →
      (∀ point : BoundaryPoint M,
        point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source →
        (extChartAt (𝓡∂ 3) center.val) point.val ∈ ball base outerRadius →
          mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = 0) →
      (∀ point ∈ ball base outerRadius, 0 ≤ point 0 → |function (parametrization point)| ≤ bound) →
      ∀ hsource : MemLp (fun point => Real.sqrt (metric point).det * source (parametrization point))
        2 (volume.restrict (ball base outerRadius ∩ NeumannReflection.upperHalfSpace (0 : SpatialIndex))),
      ‖hsource.toLp (fun point => Real.sqrt (metric point).det * source (parametrization point))‖ ≤
        sourceConstant * (1 + bound) →
      ∀ i k : SpatialIndex, ∃ second : L2D (closedBall base radius),
        HasWeakDerivAlong volume (EuclideanSpace.single k 1) (ball base radius)
          (NeumannReflection.gradientExtension 0 (fun index => partialD index (function ∘ parametrization)) i)
          (second : SpatialPoint → ℝ) ∧
        ((second : SpatialPoint → ℝ) =ᵐ[volume.restrict
          (ball base radius ∩ NeumannReflection.upperHalfSpace (0 : SpatialIndex))]
            partialD k (partialD i (function ∘ parametrization))) ∧
        ‖second‖ ≤ constant * (1 + bound) := by
  dsimp only
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
  let parametrization := shearParametrization center coefficient
  obtain ⟨constant, hnonnegative, hestimate⟩ :=
    NeumannReflection.exists_uniform_boundary_H2_of_reflected_localWeakSol operator hoperator
      base hbase hradius hradii sourceConstant hsourceConstant
  refine ⟨constant, hnonnegative, ?_⟩
  intro function source bound hbound hfunction hscalar hequation hneumann hvalue hsource hsourceNorm i k
  let scalar := function ∘ parametrization
  let forcing := fun point => Real.sqrt (metric point).det * source (parametrization point)
  have hscalarTwo : ContDiffOn ℝ 2 scalar
      (ball base outerRadius ∩ NeumannReflection.upperHalfSpace (0 : SpatialIndex)) := by
    intro point hpoint
    have hpositive : 0 < point 0 := hpoint.2
    have hregular : ContDiffAt ℝ ∞ coefficient point :=
      (hcoefficient point (hregion point hpoint.1 hpositive.le)).contDiffAt
        (change.open_source.mem_nhds (hregion point hpoint.1 hpositive.le))
    have htarget : BoundaryShear.shearMap 0 coefficient point ∈
        (extChartAt (𝓡∂ 3) center.val).target := by
      rw [← hformula]
      apply hmaps
      refine ⟨hregion point hpoint.1 hpositive.le, ?_⟩
      rw [range_modelWithCornersEuclideanHalfSpace]
      change 0 ≤ point 0
      exact hpositive.le
    have hs := shearScalar_contDiffWithinAt_two center coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) function hregular htarget
      (hfunction point hpoint.1 hpositive.le)
    exact (hs.contDiffAt (modelHalfSpace_mem_nhds_of_positive hpositive)).contDiffWithinAt
  obtain ⟨_, hgradient⟩ := NeumannReflection.reflected_value_gradient_memLp_of_contDiffOn_closedHalfBall
    base hbase outerRadius (hradius.trans hradii) scalar hscalar
  have hsourceReflected := NeumannReflection.memLp_signedExtension_on_ball 0 1 outerRadius base hbase hsource
  have hweak : LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
      (NeumannReflection.evenExtension 0 forcing) (NeumannReflection.evenExtension 0 scalar)
      (NeumannReflection.gradientExtension 0 (fun index => partialD index scalar)) :=
    sheared_scalar_localWeakSol center data change hformula hforward hinverse hcoefficient hmaps
      base hbase outerRadius hregion function source hfunction hequation hneumann extension operator
      hprincipal htransport hzeroth hextension hgradient hsourceReflected
  exact hestimate scalar forcing bound hbound hscalar hscalarTwo hvalue hsource hsourceNorm hweak i k

end BoundaryPoint

end

end JSPPenrose
