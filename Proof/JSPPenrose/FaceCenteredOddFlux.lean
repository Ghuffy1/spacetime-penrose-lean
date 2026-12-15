module

public import JSPPenrose.ArtificialDirichletWeakReflection
public import JSPPenrose.NeumannWeakGradientAtCenter

/-! Odd weak-flux reflection about an arbitrary point of the flat face. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection

private theorem odd_flux_integral_identity_at_face_center
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (flux : SpatialIndex → SpatialPoint → ℝ) (forcing : SpatialPoint → ℝ)
    (hflux : ∀ column, IntegrableOn (flux column) (upperHalfSpace normal) volume)
    (hforcing : IntegrableOn forcing (upperHalfSpace normal) volume)
    (hupper : ∀ test : SpatialPoint → ℝ,
      ContDiff ℝ ∞ test → HasCompactSupport test → tsupport test ⊆ ball base radius →
      (∀ point, point normal = 0 → test point = 0) →
        (∑ column, ∫ point in upperHalfSpace normal,
          flux column point * partialD column test point) =
            ∫ point in upperHalfSpace normal, forcing point * test point)
    (test : SpatialPoint → ℝ) (htest : IsTestFn (ball base radius) test) :
    (∑ column, ∫ point,
      signedExtension normal (-reflectionSign normal column) (flux column) point *
        partialD column test point) =
      ∫ point, signedExtension normal (-1) forcing point * test point := by
  classical
  let difference := oddScalar normal test
  have hreflectionEq : (EllipticPdes.Extension.reflectLI normal : SpatialPoint → SpatialPoint) =
      reflection normal := rfl
  have hdifferenceSmooth : ContDiff ℝ ∞ difference :=
    htest.1.sub (EllipticPdes.Extension.contDiff_comp_reflect htest.1 normal)
  have hdifferenceCompact : HasCompactSupport difference :=
    htest.2.1.sub (EllipticPdes.Extension.hasCompactSupport_comp_reflect htest.2.1 normal)
  have hdifferenceSupport : tsupport difference ⊆ ball base radius := by
    have hreflectedSupport : tsupport (fun point => test (reflection normal point)) ⊆
        ball base radius := by
      intro point hpoint
      have hpreimage : reflection normal point ∈ tsupport test := by
        have hequal := EllipticPdes.Embedding.tsupport_comp_homeomorph
          (reflection normal).toHomeomorph test
        change point ∈ tsupport (test ∘ (reflection normal).toHomeomorph) at hpoint
        rw [hequal] at hpoint
        exact hpoint
      have hball := htest.2.2 hpreimage
      simpa only [mem_ball, reflection_dist_center normal base hbase] using hball
    have hsupport : Function.support difference ⊆
        tsupport test ∪ tsupport (fun point => test (reflection normal point)) := by
      intro point hpoint
      by_cases hfirst : point ∈ tsupport test
      · exact Or.inl hfirst
      · right
        by_contra hsecond
        have hfirstValue : test point = 0 := image_eq_zero_of_notMem_tsupport hfirst
        have hsecondValue : test (reflection normal point) = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun other : SpatialPoint => test (reflection normal other)) hsecond
        exact hpoint (by simp only [difference, oddScalar, hreflectionEq, hfirstValue, hsecondValue, sub_self])
    exact (closure_minimal hsupport
      ((isClosed_tsupport test).union (isClosed_tsupport (fun point => test (reflection normal point))))).trans
        (union_subset htest.2.2 hreflectedSupport)
  have hdifferenceZero : ∀ point, point normal = 0 → difference point = 0 :=
    fun point hpoint => oddScalar_face normal test hpoint
  have htestReflection : ContDiff ℝ ∞ (test ∘ reflection normal) :=
    htest.1.comp (reflection normal).toContinuousLinearEquiv.contDiff
  have hderivative (column : SpatialIndex) (point : SpatialPoint) :
      partialD column difference point = partialD column test point -
        reflectionSign normal column * partialD column test (reflection normal point) := by
    change fderiv ℝ (test - (test ∘ reflection normal)) point (EuclideanSpace.single column 1) = _
    rw [fderiv_sub (htest.1.differentiable (by simp) point)
      (htestReflection.differentiable (by simp) point)]
    have hchain := partialDerivative_comp_reflection (htest.1.differentiable (by simp)) normal column point
    change fderiv ℝ (test ∘ reflection normal) point (EuclideanSpace.single column 1) = _ at hchain
    rw [_root_.sub_apply, hchain]
    rfl
  calc
    _ = ∑ column, ∫ point in upperHalfSpace normal,
        flux column point * partialD column difference point := by
      apply Finset.sum_congr rfl
      intro column _
      rw [integral_signedExtension_mul normal (-reflectionSign normal column) (hflux column)
        (htest.1.continuous_partialD (by simp) column) (htest.2.1.partialD column)]
      apply setIntegral_congr_fun (measurableSet_upperHalfSpace normal)
      intro point _hpoint
      change flux column point * (partialD column test point +
        -reflectionSign normal column * partialD column test (reflection normal point)) =
          flux column point * partialD column difference point
      rw [hderivative]
      ring
    _ = ∫ point in upperHalfSpace normal, forcing point * difference point :=
      hupper difference hdifferenceSmooth hdifferenceCompact hdifferenceSupport hdifferenceZero
    _ = ∫ point, signedExtension normal (-1) forcing point * test point := by
      rw [integral_signedExtension_mul normal (-1) hforcing htest.1.continuous htest.2.1]
      apply setIntegral_congr_fun (measurableSet_upperHalfSpace normal)
      intro point _hpoint
      simp only [difference, oddScalar, hreflectionEq]
      ring

private theorem odd_flux_integral_identity_of_H01_at_face_center
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (flux : SpatialIndex → SpatialPoint → ℝ) (forcing : SpatialPoint → ℝ)
    (hflux : ∀ column, IntegrableOn (flux column) (upperHalfSpace normal) volume)
    (hforcing : IntegrableOn forcing (upperHalfSpace normal) volume)
    (hzeroFlux : ∀ column point, point ∉ ball base radius → flux column point = 0)
    (hzeroForcing : ∀ point, point ∉ ball base radius → forcing point = 0)
    (hupper : ∀ graph : H1amb (ball base radius ∩ upperHalfSpace normal),
      graph ∈ H01 (ball base radius ∩ upperHalfSpace normal) →
        (∑ column, ∫ point in ball base radius ∩ upperHalfSpace normal,
          flux column point * graph column.succ point) =
            ∫ point in ball base radius ∩ upperHalfSpace normal,
              forcing point * graph 0 point)
    (test : SpatialPoint → ℝ) (htest : IsTestFn (ball base radius) test) :
    (∑ column, ∫ point,
      signedExtension normal (-reflectionSign normal column) (flux column) point *
        partialD column test point) =
      ∫ point, signedExtension normal (-1) forcing point * test point := by
  classical
  let region := ball base radius ∩ upperHalfSpace normal
  have hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  apply odd_flux_integral_identity_at_face_center normal base hbase radius flux forcing hflux hforcing _ test htest
  intro other hother hcompact hsupport hzero
  let wholeTest : IsTestFn (univ : Set SpatialPoint) other := ⟨hother, hcompact, subset_univ _⟩
  let graph := restrictAmbientH1 region wholeTest.testGraph
  have hgraph : graph ∈ H01 region :=
    flatZero_restricted_testGraph_mem_H01 normal base radius other hother
      hcompact hsupport hzero
  have hidentity := hupper graph hgraph
  have hleft (column : SpatialIndex) :
      (∫ point in region, flux column point * graph column.succ point) =
        ∫ point in upperHalfSpace normal, flux column point * partialD column other point := by
    calc
      _ = ∫ point in region, flux column point * partialD column other point := by
        apply integral_congr_ae
        filter_upwards [restrictAmbientH1_smooth_partial_ae region hregion wholeTest column] with point hpoint
        change flux column point * graph column.succ point = _
        rw [hpoint]
      _ = _ := by
        symm
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_upperHalfSpace normal) inter_subset_right
        intro point hpoint
        have hnotball : point ∉ ball base radius := fun hball => hpoint.2 ⟨hball, hpoint.1⟩
        rw [hzeroFlux column point hnotball, zero_mul]
  have hright : (∫ point in region, forcing point * graph 0 point) =
      ∫ point in upperHalfSpace normal, forcing point * other point := by
    calc
      _ = ∫ point in region, forcing point * other point := by
        apply integral_congr_ae
        filter_upwards [restrictAmbientH1_smooth_value_ae region hregion wholeTest] with point hpoint
        change forcing point * graph 0 point = _
        rw [hpoint]
      _ = _ := by
        symm
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_upperHalfSpace normal) inter_subset_right
        intro point hpoint
        have hnotball : point ∉ ball base radius := fun hball => hpoint.2 ⟨hball, hpoint.1⟩
        rw [hzeroForcing point hnotball, zero_mul]
  change (∑ column, ∫ point in region, flux column point * graph column.succ point) =
    ∫ point in region, forcing point * graph 0 point at hidentity
  simpa only [hleft, hright] using hidentity

private theorem zeroExtended_L2_integrable_at_face_center
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (value : L2D (ball base radius ∩ upperHalfSpace normal)) :
    Integrable (extendL2 (isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)) value)
      volume := by
  let region := ball base radius ∩ upperHalfSpace normal
  let hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  letI : IsFiniteMeasure (volume.restrict region) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (show region ⊆ closedBall base radius from
        fun _ hpoint => ball_subset_closedBall hpoint.1)).trans_lt
          (isCompact_closedBall base radius).measure_lt_top⟩
  have hvalue : Integrable (value : SpatialPoint → ℝ) (volume.restrict region) :=
    memLp_one_iff_integrable.mp ((Lp.memLp value).mono_exponent (by norm_num))
  exact ((integrable_indicator_iff hregion).2 hvalue).congr
    (coeFn_extendL2 hregion value).symm

theorem odd_flux_identity_of_local_L2_tests_at_face_center
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (flux : SpatialIndex → L2D (ball base radius ∩ upperHalfSpace normal))
    (forcing : L2D (ball base radius ∩ upperHalfSpace normal))
    (hlocal : ∀ test : SpatialPoint → ℝ,
      IsTestFn (ball base radius ∩ upperHalfSpace normal) test →
        (∑ column, ∫ point in ball base radius ∩ upperHalfSpace normal,
          flux column point * partialD column test point) =
          ∫ point in ball base radius ∩ upperHalfSpace normal, forcing point * test point)
    (test : SpatialPoint → ℝ) (htest : IsTestFn (ball base radius) test) :
    let region := ball base radius ∩ upperHalfSpace normal
    let hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
    (∑ column, ∫ point,
      signedExtension normal (-reflectionSign normal column) (extendL2 hregion (flux column)) point *
        partialD column test point) =
      ∫ point, signedExtension normal (-1) (extendL2 hregion forcing) point * test point := by
  classical
  let region := ball base radius ∩ upperHalfSpace normal
  let hregion : MeasurableSet region := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  let upperFlux := fun column : SpatialIndex => region.indicator (flux column : SpatialPoint → ℝ)
  let upperForcing := region.indicator (forcing : SpatialPoint → ℝ)
  have hfluxIntegrable : ∀ column, IntegrableOn (upperFlux column) (upperHalfSpace normal) volume := by
    intro column
    have h := zeroExtended_L2_integrable_at_face_center normal base radius (flux column)
    exact ((h.congr (coeFn_extendL2 hregion (flux column))).integrableOn)
  have hforcingIntegrable : IntegrableOn upperForcing (upperHalfSpace normal) volume := by
    have h := zeroExtended_L2_integrable_at_face_center normal base radius forcing
    exact ((h.congr (coeFn_extendL2 hregion forcing)).integrableOn)
  have hupper : ∀ graph : H1amb region, graph ∈ H01 region →
      (∑ column, ∫ point in region, upperFlux column point * graph column.succ point) =
        ∫ point in region, upperForcing point * graph 0 point := by
    intro graph hgraph
    have h := integral_flux_identity_on_H01_of_tests flux forcing hlocal hgraph
    have hleft (column : SpatialIndex) :
        (∫ point in region, upperFlux column point * graph column.succ point) =
          ∫ point in region, flux column point * graph column.succ point := by
      apply setIntegral_congr_fun hregion
      intro point hpoint
      simp only [upperFlux, indicator_of_mem hpoint]
    have hright : (∫ point in region, upperForcing point * graph 0 point) =
        ∫ point in region, forcing point * graph 0 point := by
      apply setIntegral_congr_fun hregion
      intro point hpoint
      simp only [upperForcing, indicator_of_mem hpoint]
    simpa only [hleft, hright] using h
  have hindicatorIdentity := odd_flux_integral_identity_of_H01_at_face_center normal base hbase radius upperFlux upperForcing
    hfluxIntegrable hforcingIntegrable
    (fun column point hpoint => indicator_of_notMem (fun hmem : point ∈ region => hpoint hmem.1) _)
    (fun point hpoint => indicator_of_notMem (fun hmem : point ∈ region => hpoint hmem.1) _)
    hupper test htest
  have hreflection : QuasiMeasurePreserving (reflection normal) volume volume :=
    (reflection normal).measurePreserving.quasiMeasurePreserving
  have hsource : signedExtension normal (-1) (extendL2 hregion forcing)
      =ᵐ[volume] signedExtension normal (-1) upperForcing := by
    filter_upwards [coeFn_extendL2 hregion forcing,
      hreflection.ae_eq_comp (coeFn_extendL2 hregion forcing)] with point hpoint hreflected
    by_cases hnormal : 0 ≤ point normal
    · simpa only [signedExtension_of_nonneg normal (-1) _ hnormal] using hpoint
    · simp only [signedExtension_of_neg normal (-1) _ (lt_of_not_ge hnormal), Function.comp_apply] at *
      rw [hreflected]
  have hflux (column : SpatialIndex) :
      signedExtension normal (-reflectionSign normal column) (extendL2 hregion (flux column))
        =ᵐ[volume] signedExtension normal (-reflectionSign normal column) (upperFlux column) := by
    filter_upwards [coeFn_extendL2 hregion (flux column),
      hreflection.ae_eq_comp (coeFn_extendL2 hregion (flux column))] with point hpoint hreflected
    by_cases hnormal : 0 ≤ point normal
    · simpa only [signedExtension_of_nonneg normal _ _ hnormal] using hpoint
    · simp only [signedExtension_of_neg normal _ _ (lt_of_not_ge hnormal), Function.comp_apply] at *
      rw [hreflected]
  calc
    _ = ∑ column, ∫ point,
        signedExtension normal (-reflectionSign normal column) (upperFlux column) point *
          partialD column test point := by
      apply Finset.sum_congr rfl
      intro column _
      apply integral_congr_ae
      filter_upwards [hflux column] with point hpoint
      rw [hpoint]
    _ = ∫ point, signedExtension normal (-1) upperForcing point * test point := hindicatorIdentity
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hsource] with point hpoint
      rw [hpoint]

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
