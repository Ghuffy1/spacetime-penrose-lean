module

public import JSPPenrose.HalfSpaceBoundaryFlux

/-!
Compactly supported tests that are continuously differentiable on the
closed half-space satisfy the same Green formula. The test derivative
is evaluated only in the open half-space.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.HalfSpaceClassicalWeakForm

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff

theorem integral_within_test_defect_eq_boundary_flux
    (normal : SpatialIndex) (flux : CartesianPoint → CartesianPoint)
    (source test : CartesianPoint → ℝ)
    (htest : ContDiffOn ℝ 1 test (closedUpper normal)) (hsupport : HasCompactSupport test)
    (hflux : ∀ point ∈ tsupport test, point ∈ closedUpper normal →
      ContDiffWithinAt ℝ 1 flux (closedUpper normal) point)
    (hequation : ∀ point ∈ tsupport test, point ∈ upper normal →
      cartesianDivergence flux point = -source point) :
    Integrable (fun point : Fin 2 → ℝ =>
      test (normal.insertNth 0 point) * flux (normal.insertNth 0 point) normal) volume ∧
    IntegrableOn (fun point =>
      (∑ index, fderiv ℝ test point (Pi.single index 1) * flux point index) -
        test point * source point) (upper normal) volume ∧
      (∫ point in upper normal,
        (∑ index, fderiv ℝ test point (Pi.single index 1) * flux point index) -
          test point * source point) =
        -(∫ point : Fin 2 → ℝ, test (normal.insertNth 0 point) *
          flux (normal.insertNth 0 point) normal) := by
  let field : CartesianPoint → CartesianPoint := fun point => test point • flux point
  have hfieldSupport : HasCompactSupport field := hsupport.smul_right
  have hfieldRegular : ContDiffOn ℝ 1 field (closedUpper normal) := by
    intro point hpoint
    by_cases hsupportPoint : point ∈ tsupport test
    · exact (htest point hpoint).smul (hflux point hsupportPoint hpoint)
    · have hzeroTest : test =ᶠ[𝓝 point] 0 := notMem_tsupport_iff_eventuallyEq.mp hsupportPoint
      have hzeroField : field =ᶠ[𝓝 point] 0 := by
        filter_upwards [hzeroTest] with other hother
        simp only [field, hother, Pi.zero_apply, zero_smul]
      exact contDiffWithinAt_const.congr_of_eventuallyEq_of_mem
        (hzeroField.filter_mono nhdsWithin_le_nhds) hpoint
  let derivative := fderivWithin ℝ field (closedUpper normal)
  have hderivativeContinuous : ContinuousOn derivative (closedUpper normal) :=
    hfieldRegular.continuousOn_fderivWithin (uniqueDiffOn_closedUpper normal) le_rfl
  have hactualDerivative (point : CartesianPoint) (hpoint : point ∈ upper normal) :
      HasFDerivAt field (derivative point) point := by
    have hregular := hfieldRegular.contDiffAt (closedUpper_mem_nhds normal hpoint)
    simpa only [derivative, fderivWithin_of_mem_nhds (closedUpper_mem_nhds normal hpoint)] using
      (hregular.differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨hintegrable, hboundaryIntegrable, hintegral⟩ := integral_divergence_eq_boundary_flux normal
    field derivative hfieldSupport hfieldRegular.continuousOn hderivativeContinuous hactualDerivative
  have hdefect (point : CartesianPoint) (hpoint : point ∈ upper normal) :
      derivativeTrace (derivative point) =
        (∑ index, fderiv ℝ test point (Pi.single index 1) * flux point index) -
          test point * source point := by
    rw [← (hactualDerivative point hpoint).fderiv]
    by_cases hsupportPoint : point ∈ tsupport test
    · have hclosed : point ∈ closedUpper normal := by
        change 0 ≤ point normal
        exact (show 0 < point normal from hpoint).le
      have hfluxAt : DifferentiableAt ℝ flux point :=
        ((hflux point hsupportPoint hclosed).contDiffAt
          (closedUpper_mem_nhds normal hpoint)).differentiableAt one_ne_zero
      have hproduct := (((htest point hclosed).contDiffAt
        (closedUpper_mem_nhds normal hpoint)).differentiableAt one_ne_zero).hasFDerivAt.smul
        hfluxAt.hasFDerivAt
      change HasFDerivAt field
        (test point • fderiv ℝ flux point + (fderiv ℝ test point).smulRight (flux point)) point at hproduct
      rw [hproduct.fderiv]
      simp only [derivativeTrace, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
      rw [← Finset.mul_sum]
      have hdiv := hequation point hsupportPoint hpoint
      change (test point * cartesianDivergence flux point) +
        (∑ index, fderiv ℝ test point (Pi.single index 1) * flux point index) = _
      rw [hdiv]
      ring
    · have hzeroTest : test =ᶠ[𝓝 point] 0 := notMem_tsupport_iff_eventuallyEq.mp hsupportPoint
      have hzeroField : field =ᶠ[𝓝 point] 0 := by
        filter_upwards [hzeroTest] with other hother
        simp only [field, hother, Pi.zero_apply, zero_smul]
      rw [hzeroField.fderiv_eq, fderiv_zero,
        fderiv_of_notMem_tsupport ℝ hsupportPoint,
        image_eq_zero_of_notMem_tsupport hsupportPoint]
      simp only [derivativeTrace, zero_apply, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, sub_zero]
  refine ⟨?_, hintegrable.congr_fun hdefect (measurableSet_upper normal), ?_⟩
  · simpa only [field, Pi.smul_apply, smul_eq_mul] using hboundaryIntegrable
  · simpa only [field, Pi.smul_apply, smul_eq_mul] using
      (setIntegral_congr_fun (measurableSet_upper normal) hdefect).symm.trans hintegral

theorem spatial_within_test_defect_eq_boundary_flux
    (normal : SpatialIndex) (flux : SpatialPoint → CartesianPoint)
    (source test : SpatialPoint → ℝ)
    (htest : ContDiffOn ℝ 1 test {point | 0 ≤ point normal}) (hsupport : HasCompactSupport test)
    (hflux : ∀ point ∈ tsupport test, 0 ≤ point normal →
      ContDiffWithinAt ℝ 1 flux {other | 0 ≤ other normal} point)
    (hequation : ∀ point ∈ tsupport test, 0 < point normal →
      spatialDivergence flux point = -source point) :
    Integrable (fun point : Fin 2 → ℝ =>
      test (spatialBoundaryPoint normal point) * flux (spatialBoundaryPoint normal point) normal) volume ∧
    IntegrableOn (fun point =>
      (∑ index, partialDerivative index test point * flux point index) -
        test point * source point) {point | 0 < point normal} volume ∧
      (∫ point in {point : SpatialPoint | 0 < point normal},
        (∑ index, partialDerivative index test point * flux point index) -
          test point * source point) =
        -(∫ point : Fin 2 → ℝ, test (spatialBoundaryPoint normal point) *
          flux (spatialBoundaryPoint normal point) normal) := by
  let coordinates := cartesianCoordinates
  let cartesianFlux : CartesianPoint → CartesianPoint := flux ∘ coordinates.symm
  let cartesianTest : CartesianPoint → ℝ := test ∘ coordinates.symm
  let cartesianSource : CartesianPoint → ℝ := source ∘ coordinates.symm
  have hmaps : MapsTo coordinates.symm (closedUpper normal)
      {point : SpatialPoint | 0 ≤ point normal} := by
    intro point hpoint
    exact hpoint
  have htestCartesian : ContDiffOn ℝ 1 cartesianTest (closedUpper normal) :=
    htest.comp coordinates.symm.contDiff.contDiffOn hmaps
  have hsupportCartesian : HasCompactSupport cartesianTest :=
    hsupport.comp_homeomorph coordinates.symm.toHomeomorph
  have hsupportImage {point : CartesianPoint} (hpoint : point ∈ tsupport cartesianTest) :
      coordinates.symm point ∈ tsupport test := by
    change point ∈ tsupport (test ∘ coordinates.symm.toHomeomorph) at hpoint
    rw [tsupport_comp_eq_preimage test coordinates.symm.toHomeomorph] at hpoint
    exact hpoint
  have hfluxCartesian : ∀ point ∈ tsupport cartesianTest, point ∈ closedUpper normal →
      ContDiffWithinAt ℝ 1 cartesianFlux (closedUpper normal) point := by
    intro point hpoint hupper
    exact (hflux (coordinates.symm point) (hsupportImage hpoint) hupper).comp point
      coordinates.symm.contDiff.contDiffWithinAt hmaps
  have hdirection (index : SpatialIndex) :
      coordinates.symm (Pi.single index 1) = spatialDirection index := by rfl
  have hfluxDerivative (point : CartesianPoint) (hpoint : point ∈ tsupport cartesianTest)
      (hupper : point ∈ upper normal) :
      fderiv ℝ cartesianFlux point =
        (fderiv ℝ flux (coordinates.symm point)).comp coordinates.symm.toContinuousLinearMap := by
    have hnonnegative : 0 ≤ (coordinates.symm point) normal :=
      (show 0 < point normal from hupper).le
    have hregular := hflux (coordinates.symm point) (hsupportImage hpoint) hnonnegative
    have hneighborhood : {other : SpatialPoint | 0 ≤ other normal} ∈ 𝓝 (coordinates.symm point) := by
      apply mem_of_superset
        ((isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous).mem_nhds hupper)
      exact fun _ h => h.le
    exact (((hregular.contDiffAt hneighborhood).differentiableAt one_ne_zero).hasFDerivAt.comp
      point coordinates.symm.hasFDerivAt).fderiv
  have hcartesianDivergence (point : CartesianPoint) (hpoint : point ∈ tsupport cartesianTest)
      (hupper : point ∈ upper normal) :
      cartesianDivergence cartesianFlux point = spatialDivergence flux (coordinates.symm point) := by
    unfold cartesianDivergence spatialDivergence
    rw [hfluxDerivative point hpoint hupper]
    simp only [ContinuousLinearMap.comp_apply]
    apply Finset.sum_congr rfl
    intro index _
    change fderiv ℝ flux (coordinates.symm point) (coordinates.symm (Pi.single index 1)) index = _
    rw [hdirection]
  have hcartesianEquation : ∀ point ∈ tsupport cartesianTest, point ∈ upper normal →
      cartesianDivergence cartesianFlux point = -cartesianSource point := by
    intro point hpoint hupper
    rw [hcartesianDivergence point hpoint hupper]
    exact hequation (coordinates.symm point) (hsupportImage hpoint) hupper
  obtain ⟨hboundaryIntegrable, hintegrable, hintegral⟩ := integral_within_test_defect_eq_boundary_flux normal
    cartesianFlux cartesianSource cartesianTest htestCartesian hsupportCartesian hfluxCartesian
    hcartesianEquation
  let defect : SpatialPoint → ℝ := fun point =>
    (∑ index, partialDerivative index test point * flux point index) - test point * source point
  have htestDerivative (point : CartesianPoint) (hpoint : point ∈ upper normal) :
      fderiv ℝ cartesianTest point =
        (fderiv ℝ test (coordinates.symm point)).comp coordinates.symm.toContinuousLinearMap := by
    have hnonnegative : 0 ≤ (coordinates.symm point) normal :=
      (show 0 < point normal from hpoint).le
    have hneighborhood : {other : SpatialPoint | 0 ≤ other normal} ∈ 𝓝 (coordinates.symm point) := by
      apply mem_of_superset
        ((isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous).mem_nhds hpoint)
      exact fun _ h => h.le
    have htestAt := ((htest (coordinates.symm point) hnonnegative).contDiffAt
      hneighborhood).differentiableAt one_ne_zero
    exact (htestAt.hasFDerivAt.comp point coordinates.symm.hasFDerivAt).fderiv
  let cartesianDefect : CartesianPoint → ℝ := fun point =>
    (∑ index, fderiv ℝ cartesianTest point (Pi.single index 1) * cartesianFlux point index) -
      cartesianTest point * cartesianSource point
  have hdefectCartesian : EqOn cartesianDefect (defect ∘ coordinates.symm) (upper normal) := by
    intro point hpoint
    simp only [cartesianDefect, htestDerivative point hpoint, ContinuousLinearMap.comp_apply,
      cartesianFlux, cartesianTest, cartesianSource, defect, Function.comp_apply,
      partialDerivative]
    congr 1
  have hdefectIntegral : (∫ point in upper normal, cartesianDefect point) =
      ∫ point in upper normal, (defect ∘ coordinates.symm) point :=
    setIntegral_congr_fun (measurableSet_upper normal) hdefectCartesian
  have hdefectIntegrable : IntegrableOn (defect ∘ coordinates.symm) (upper normal) volume :=
    hintegrable.congr_fun hdefectCartesian (measurableSet_upper normal)
  have hmeasure : MeasurePreserving coordinates.symm volume volume :=
    PiLp.volume_preserving_toLp SpatialIndex
  have hpreimage : coordinates.symm ⁻¹' {point : SpatialPoint | 0 < point normal} = upper normal := rfl
  have hintegrableSpatial : IntegrableOn defect {point : SpatialPoint | 0 < point normal} volume := by
    rw [← hpreimage] at hdefectIntegrable
    exact (hmeasure.integrableOn_comp_preimage coordinates.symm.toHomeomorph.measurableEmbedding).mp
      hdefectIntegrable
  have hchange := hmeasure.setIntegral_preimage_emb
    coordinates.symm.toHomeomorph.measurableEmbedding defect {point : SpatialPoint | 0 < point normal}
  rw [hpreimage] at hchange
  change (∫ point in upper normal, (defect ∘ coordinates.symm) point) =
    ∫ point in {point : SpatialPoint | 0 < point normal}, defect point at hchange
  rw [← hdefectIntegral] at hchange
  refine ⟨?_, hintegrableSpatial, ?_⟩
  · simpa only [cartesianTest, cartesianFlux, Function.comp_apply, coordinates,
      spatialBoundaryPoint] using hboundaryIntegrable
  · simpa only [cartesianTest, cartesianFlux, Function.comp_apply, coordinates,
      spatialBoundaryPoint] using hchange.symm.trans hintegral


end JSPPenrose.HalfSpaceClassicalWeakForm
