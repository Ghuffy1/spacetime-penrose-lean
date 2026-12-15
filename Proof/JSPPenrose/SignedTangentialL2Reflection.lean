module

public import JSPPenrose.ArtificialDirichletTangentialSource
public import JSPPenrose.TangentialSignedWeakPair
public import JSPPenrose.NeumannWeakGradientAtCenter

/-! Tangential L2 weak derivatives pass through either signed reflection. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

private theorem tendsto_normal_slabCut_one
    (normal : SpatialIndex) {point : SpatialPoint}
    (hpoint : point ∈ upperHalfSpace normal) :
    Tendsto (fun n : ℕ => EllipticPdes.Extension.slabCut (EuclideanSpace.proj normal)
      ((n + 1 : ℝ)⁻¹) point) atTop (𝓝 1) := by
  change 0 < point normal at hpoint
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / point normal)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  refine (EllipticPdes.Extension.slabCut_eq_one (by positivity) ?_).symm
  have hmn : (2 : ℝ) / point normal < (n : ℝ) + 1 := by
    have hcast : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [div_lt_iff₀ hpoint] at hmn
  change 2 * (n + 1 : ℝ)⁻¹ ≤ point normal
  rw [inv_eq_one_div, mul_one_div, div_le_iff₀ (by positivity)]
  linarith


theorem integral_upper_tangential_of_L2
    (normal direction : SpatialIndex) (hdirection : direction ≠ normal)
    (base : SpatialPoint) (radius : ℝ)
    (function derivative : L2D (ball base radius ∩ upperHalfSpace normal))
    (hderivative : HasWeakDerivOn (ball base radius ∩ upperHalfSpace normal)
      direction function derivative)
    (test : SpatialPoint → ℝ) (htest : IsTestFn (ball base radius) test) :
    (∫ point in ball base radius ∩ upperHalfSpace normal,
      function point * partialD direction test point) =
      -(∫ point in ball base radius ∩ upperHalfSpace normal, derivative point * test point) := by
  let region := ball base radius ∩ upperHalfSpace normal
  have hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  let cut (index : ℕ) : SpatialPoint → ℝ :=
    EllipticPdes.Extension.slabCut (EuclideanSpace.proj normal) ((index + 1 : ℝ)⁻¹)
  have hcut (index : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cut index) :=
    EllipticPdes.Extension.contDiff_slabCut _ _
  have hcutDerivative (index : ℕ) (point : SpatialPoint) : partialD direction (cut index) point = 0 := by
    change fderiv ℝ (cut index) point (EuclideanSpace.single direction 1) = 0
    rw [EllipticPdes.Extension.fderiv_slabCut]
    change deriv Real.smoothTransition _ *
      (EuclideanSpace.single direction (1 : ℝ) normal / ((index + 1 : ℝ)⁻¹)) = 0
    simp [Ne.symm hdirection]
  have hcutSupport (index : ℕ) : tsupport (fun point => cut index point * test point) ⊆ region := by
    exact subset_inter
      (tsupport_mul_subset_right.trans htest.tsupport_subset)
      (EllipticPdes.Extension.tsupport_mul_slabCut_subset (by positivity) test)
  have hidentity (index : ℕ) :
      (∫ point in region, (function point * partialD direction test point) * cut index point) =
        -(∫ point in region, (derivative point * test point) * cut index point) := by
    have h := hderivative (fun point => cut index point * test point)
      ((hcut index).mul htest.contDiff) htest.hasCompactSupport.mul_left (hcutSupport index)
    have hproduct (point : SpatialPoint) :
        partialD direction (fun other => cut index other * test other) point =
          cut index point * partialD direction test point := by
      have hcalc := (((hcut index).differentiable (by simp) point).hasFDerivAt.mul
        (htest.contDiff.differentiable (by simp) point).hasFDerivAt).fderiv
      change fderiv ℝ (cut index * test) point _ = _
      rw [hcalc]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      change cut index point * partialD direction test point +
        test point * partialD direction (cut index) point = _
      rw [hcutDerivative index point, mul_zero, add_zero]
    calc
      _ = ∫ point in region, function point * partialD direction (fun other => cut index other * test other) point := by
        apply integral_congr_ae
        exact Eventually.of_forall fun point => by
          change function point * partialD direction test point * cut index point =
            function point * partialD direction (fun other => cut index other * test other) point
          rw [hproduct]
          ring
      _ = -(∫ point in region, derivative point * (cut index point * test point)) := h
      _ = _ := congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun point => by ring))
  have hfunctionIntegral : IntegrableOn
      (fun point => function point * partialD direction test point) region volume :=
    (Lp.memLp function).integrable_mul
      ((htest.contDiff.continuous_partialD (by simp) direction).memLp_of_hasCompactSupport (p := 2)
        (htest.hasCompactSupport.partialD direction))
  have hderivativeIntegral : IntegrableOn
      (fun point => derivative point * test point) region volume :=
    (Lp.memLp derivative).integrable_mul
      (htest.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) htest.hasCompactSupport)
  have hcutBound (index : ℕ) (point : SpatialPoint) : ‖cut index point‖ ≤ (1 : ℝ) :=
    EllipticPdes.Extension.norm_slabCut_le_one _ _ _
  have hcutLimit (point : SpatialPoint) (hpoint : point ∈ region) :
      Tendsto (fun index => cut index point) atTop (𝓝 (1 : ℝ)) :=
    tendsto_normal_slabCut_one normal hpoint.2
  have hleftLimit := EllipticPdes.Extension.tendsto_setIntegral_mul hregion hfunctionIntegral
    (fun index => (hcut index).continuous) hcutBound hcutLimit
  have hrightLimit := EllipticPdes.Extension.tendsto_setIntegral_mul hregion hderivativeIntegral
    (fun index => (hcut index).continuous) hcutBound hcutLimit
  simpa only [mul_one] using tendsto_nhds_unique (hleftLimit.congr hidentity) hrightLimit.neg

theorem signed_tangential_integral_identity_at_face_center
    (normal direction : SpatialIndex) (hdirection : direction ≠ normal)
    (base : SpatialPoint) (hbase : base normal = 0) (radius sign : ℝ)
    (function derivative : L2D (ball base radius ∩ upperHalfSpace normal))
    (hderivative : HasWeakDerivOn (ball base radius ∩ upperHalfSpace normal)
      direction function derivative)
    (test : SpatialPoint → ℝ) (htest : IsTestFn (ball base radius) test) :
    let region := ball base radius ∩ upperHalfSpace normal
    let hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
    (∫ point, signedExtension normal sign (extendL2 hregion function) point * partialD direction test point) =
      -(∫ point, signedExtension normal sign (extendL2 hregion derivative) point * test point) := by
  let region := ball base radius ∩ upperHalfSpace normal
  let hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  let reflectedTest := fun point => test point + sign * test (reflection normal point)
  have hreflectionTest : ContDiff ℝ (⊤ : ℕ∞) (test ∘ reflection normal) :=
    htest.contDiff.comp (reflection normal).toContinuousLinearEquiv.contDiff
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) reflectedTest :=
    htest.contDiff.add (contDiff_const.mul hreflectionTest)
  have hcompact : HasCompactSupport reflectedTest :=
    htest.hasCompactSupport.add ((htest.hasCompactSupport.comp_homeomorph
      (reflection normal).toHomeomorph).mul_left)
  have hsupport : tsupport reflectedTest ⊆ ball base radius := by
    have hreflected : tsupport (fun point => sign * test (reflection normal point)) ⊆ ball base radius := by
      apply tsupport_mul_subset_right.trans
      intro point hpoint
      have hpreimage : reflection normal point ∈ tsupport test := by
        have h := EllipticPdes.Embedding.tsupport_comp_homeomorph (reflection normal).toHomeomorph test
        change point ∈ tsupport (test ∘ (reflection normal).toHomeomorph) at hpoint
        rw [h] at hpoint
        exact hpoint
      simpa only [mem_ball, reflection_dist_center normal base hbase] using htest.tsupport_subset hpreimage
    exact (tsupport_add _ _).trans (union_subset htest.tsupport_subset hreflected)
  have hpartial (point : SpatialPoint) : partialD direction reflectedTest point =
      partialD direction test point + sign * partialD direction test (reflection normal point) := by
    have hreflection := partialDerivative_comp_reflection
      (htest.contDiff.differentiable (by simp)) normal direction point
    have hsum := ((htest.contDiff.differentiable (by simp) point).hasFDerivAt.add
      ((hreflectionTest.differentiable (by simp) point).hasFDerivAt.const_mul sign)).fderiv
    have hevaluated := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ =>
      derivative (EuclideanSpace.single direction 1)) hsum
    have hformula : partialD direction reflectedTest point =
        partialD direction test point + sign *
          NeumannReflection.partialDerivative direction (fun other => test (reflection normal other)) point := by
      simpa only [reflectedTest, partialD, NeumannReflection.partialDerivative, Pi.add_apply, Function.comp_apply,
        ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, spatialDirection] using! hevaluated
    rw [hformula, hreflection]
    simp only [reflectionSign, if_neg hdirection, one_mul]
    <;> rfl
  letI : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (show region ⊆ closedBall base radius from
      inter_subset_left.trans ball_subset_closedBall)).trans_lt (isCompact_closedBall _ _).measure_lt_top⟩
  have hzeroExtended (value : L2D region) : Integrable (extendL2 hregion value : SpatialPoint → ℝ) volume := by
    have hvalue := (Lp.memLp value).integrable (by norm_num)
    exact ((integrable_indicator_iff hregion).2 hvalue).congr (coeFn_extendL2 hregion value).symm
  have hlocal (value : L2D region) (weight : SpatialPoint → ℝ) :
      (∫ point in upperHalfSpace normal, extendL2 hregion value point * weight point) =
        ∫ point in region, value point * weight point := by
    calc
      _ = ∫ point in upperHalfSpace normal,
          region.indicator (fun other => value other * weight other) point := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (coeFn_extendL2 hregion value)] with point hpoint
        rw [hpoint]
        by_cases hmember : point ∈ region
        · rw [indicator_of_mem hmember, indicator_of_mem hmember]
        · rw [indicator_of_notMem hmember, indicator_of_notMem hmember, zero_mul]
      _ = ∫ point in upperHalfSpace normal ∩ region, value point * weight point :=
        setIntegral_indicator hregion
      _ = _ := by rw [inter_eq_right.mpr (show region ⊆ upperHalfSpace normal from inter_subset_right)]
  have hleft :
      (∫ point, signedExtension normal sign (extendL2 hregion function) point * partialD direction test point) =
        ∫ point in region, function point * partialD direction reflectedTest point := by
    rw [integral_signedExtension_mul normal sign (hzeroExtended function).integrableOn
      (htest.contDiff.continuous_partialD (by simp) direction) (htest.hasCompactSupport.partialD direction)]
    rw [hlocal]
    apply integral_congr_ae
    exact Eventually.of_forall fun point => by
      change function point * (partialD direction test point +
        sign * partialD direction test (reflection normal point)) =
          function point * partialD direction reflectedTest point
      rw [hpartial]
  have hright :
      (∫ point, signedExtension normal sign (extendL2 hregion derivative) point * test point) =
        ∫ point in region, derivative point * reflectedTest point := by
    rw [integral_signedExtension_mul normal sign (hzeroExtended derivative).integrableOn
      htest.contDiff.continuous htest.hasCompactSupport]
    exact hlocal derivative reflectedTest
  change (∫ point, signedExtension normal sign (extendL2 hregion function) point *
    partialD direction test point) =
      -(∫ point, signedExtension normal sign (extendL2 hregion derivative) point * test point)
  rw [hleft, hright]
  exact integral_upper_tangential_of_L2 normal direction hdirection base radius function derivative
    hderivative reflectedTest ⟨hsmooth, hcompact, hsupport⟩

theorem exists_signed_tangential_weakDerivative_at_face_center
    (normal direction : SpatialIndex) (hdirection : direction ≠ normal)
    (base : SpatialPoint) (hbase : base normal = 0) (radius sign : ℝ)
    (function derivative : L2D (ball base radius ∩ upperHalfSpace normal))
    (hderivative : HasWeakDerivOn (ball base radius ∩ upperHalfSpace normal)
      direction function derivative) :
    let region := ball base radius ∩ upperHalfSpace normal
    let hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
    ∃ extendedFunction extendedDerivative : L2D (ball base radius),
      HasWeakDerivOn (ball base radius) direction extendedFunction extendedDerivative ∧
      ((extendedFunction : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
        signedExtension normal sign (extendL2 hregion function)) ∧
      ((extendedDerivative : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
        signedExtension normal sign (extendL2 hregion derivative)) := by
  let region := ball base radius ∩ upperHalfSpace normal
  let hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  let whole := ball base radius
  have hLp (value : L2D region) :
      MemLp (signedExtension normal sign (extendL2 hregion value)) 2 (volume.restrict whole) := by
    apply memLp_signedExtension_on_ball normal sign radius base hbase
    exact (Lp.memLp (extendL2 hregion value)).mono_measure Measure.restrict_le_self
  let extendedFunction := (hLp function).toLp (signedExtension normal sign (extendL2 hregion function))
  let extendedDerivative := (hLp derivative).toLp (signedExtension normal sign (extendL2 hregion derivative))
  have hfunctionAE : (extendedFunction : SpatialPoint → ℝ) =ᵐ[volume.restrict whole]
      signedExtension normal sign (extendL2 hregion function) := (hLp function).coeFn_toLp
  have hderivativeAE : (extendedDerivative : SpatialPoint → ℝ) =ᵐ[volume.restrict whole]
      signedExtension normal sign (extendL2 hregion derivative) := (hLp derivative).coeFn_toLp
  refine ⟨extendedFunction, extendedDerivative, ?_, hfunctionAE, hderivativeAE⟩
  intro test htest hsupport hsubset
  have hwhole := signed_tangential_integral_identity_at_face_center
    normal direction hdirection base hbase radius sign function derivative hderivative
    test ⟨htest, hsupport, hsubset⟩
  have hfunctionIntegral :
      (∫ point in whole, extendedFunction point * partialD direction test point) =
        ∫ point, signedExtension normal sign (extendL2 hregion function) point * partialD direction test point := by
    calc
      _ = ∫ point in whole, signedExtension normal sign (extendL2 hregion function) point *
          partialD direction test point := by
        apply integral_congr_ae
        filter_upwards [hfunctionAE] with point hpoint
        rw [hpoint]
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hpoint
        have hnot : point ∉ tsupport test := fun hmember => hpoint (hsubset hmember)
        unfold partialD
        rw [fderiv_of_notMem_tsupport ℝ hnot]
        simp
  have hderivativeIntegral :
      (∫ point in whole, extendedDerivative point * test point) =
        ∫ point, signedExtension normal sign (extendL2 hregion derivative) point * test point := by
    calc
      _ = ∫ point in whole, signedExtension normal sign (extendL2 hregion derivative) point * test point := by
        apply integral_congr_ae
        filter_upwards [hderivativeAE] with point hpoint
        rw [hpoint]
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hpoint
        rw [image_eq_zero_of_notMem_tsupport (fun hmember => hpoint (hsubset hmember)), mul_zero]
  rw [hfunctionIntegral, hderivativeIntegral]
  exact hwhole

theorem exists_tangential_weakDerivative_of_signed_L2_at_face_center
    (normal direction : SpatialIndex) (hdirection : direction ≠ normal)
    (base : SpatialPoint) (hbase : base normal = 0) (radius sign : ℝ)
    (function derivative : L2D (ball base radius ∩ upperHalfSpace normal))
    (hderivative : HasWeakDerivOn (ball base radius ∩ upperHalfSpace normal)
      direction function derivative)
    (extendedFunction : L2D (ball base radius))
    (hfunction : (extendedFunction : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
      signedExtension normal sign
        (extendL2 (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)) function)) :
    ∃ extendedDerivative : L2D (ball base radius),
      HasWeakDerivOn (ball base radius) direction extendedFunction extendedDerivative ∧
      ((extendedDerivative : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
        signedExtension normal sign
          (extendL2 (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)) derivative)) := by
  obtain ⟨constructedFunction, extendedDerivative, hweak, hconstructed, hrepr⟩ :=
    exists_signed_tangential_weakDerivative_at_face_center normal direction hdirection base hbase radius sign
      function derivative hderivative
  have hequal : constructedFunction = extendedFunction := Lp.ext (hconstructed.trans hfunction.symm)
  exact ⟨extendedDerivative, hequal ▸ hweak, hrepr⟩

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
