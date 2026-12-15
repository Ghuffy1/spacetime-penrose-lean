module

public import JSPPenrose.ShearedScalarWeakForm
public import JSPPenrose.ScalarSourceL2Bound

/-!
The cutoff energy identity uses only one-sided C2 regularity of the scalar
and one-sided C1 regularity of its flux. Its cutoff can meet the flat face.
The homogeneous normal flux condition removes the boundary contribution.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold Matrix MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose

theorem integral_spatialDivergence_halfSpace_eq_zero
    (field : SpatialPoint → CartesianPoint) (hsupport : HasCompactSupport field)
    (hfield : ContDiffOn ℝ 1 field (range (𝓡∂ 3)))
    (hzeroNormal : ∀ point, point 0 = 0 → field point 0 = 0) :
    IntegrableOn (spatialDivergence field) {point : SpatialPoint | 0 < point 0} volume ∧
      (∫ point in {point : SpatialPoint | 0 < point 0}, spatialDivergence field point) = 0 := by
  let coordinates := HalfSpaceClassicalWeakForm.cartesianCoordinates
  let cartesianField := field ∘ coordinates.symm
  let derivative := fderivWithin ℝ cartesianField (HalfSpaceClassicalWeakForm.closedUpper 0)
  have hcartesian : ContDiffOn ℝ 1 cartesianField (HalfSpaceClassicalWeakForm.closedUpper 0) := by
    intro point hpoint
    have hmaps : MapsTo coordinates.symm (HalfSpaceClassicalWeakForm.closedUpper 0)
        (range (𝓡∂ 3)) := by
      intro other hother
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hother
    exact (hfield (coordinates.symm point) (hmaps hpoint)).comp point
      coordinates.symm.contDiff.contDiffWithinAt hmaps
  have hderivative : ContinuousOn derivative (HalfSpaceClassicalWeakForm.closedUpper 0) :=
    hcartesian.continuousOn_fderivWithin (HalfSpaceClassicalWeakForm.uniqueDiffOn_closedUpper 0) le_rfl
  have hactual (point : CartesianPoint) (hpoint : point ∈ HalfSpaceClassicalWeakForm.upper 0) :
      HasFDerivAt cartesianField (derivative point) point := by
    simpa only [derivative, fderivWithin_of_mem_nhds
      (HalfSpaceClassicalWeakForm.closedUpper_mem_nhds 0 hpoint)] using
      ((hcartesian.contDiffAt (HalfSpaceClassicalWeakForm.closedUpper_mem_nhds 0 hpoint)).differentiableAt
        one_ne_zero).hasFDerivAt
  obtain ⟨hintegrable, hintegral⟩ := HalfSpaceClassicalWeakForm.integral_divergence_eq_zero_of_zero_normal
    0 cartesianField derivative (hsupport.comp_homeomorph coordinates.symm.toHomeomorph)
    hcartesian.continuousOn hderivative hactual (fun point hpoint => hzeroNormal _ hpoint)
  have htrace (point : CartesianPoint) (hpoint : point ∈ HalfSpaceClassicalWeakForm.upper 0) :
      HalfSpaceClassicalWeakForm.derivativeTrace (derivative point) =
        spatialDivergence field (coordinates.symm point) := by
    have hpositive : 0 < (coordinates.symm point) 0 := hpoint
    have hfieldAt := (hfield.contDiffAt (modelHalfSpace_mem_nhds_of_positive hpositive)).differentiableAt
      one_ne_zero
    have hchain := (hfieldAt.hasFDerivAt.comp point coordinates.symm.hasFDerivAt).fderiv
    rw [← (hactual point hpoint).fderiv, hchain]
    simp only [HalfSpaceClassicalWeakForm.derivativeTrace, spatialDivergence, ContinuousLinearMap.comp_apply]
    apply Finset.sum_congr rfl
    intro index _
    rfl
  have hmeasurable := HalfSpaceClassicalWeakForm.measurableSet_upper (0 : SpatialIndex)
  have hintegrableComposition : IntegrableOn ((spatialDivergence field) ∘ coordinates.symm)
      (HalfSpaceClassicalWeakForm.upper 0) volume :=
    hintegrable.congr_fun htrace hmeasurable
  have hmeasure : MeasurePreserving coordinates.symm volume volume := PiLp.volume_preserving_toLp SpatialIndex
  have hpreimage : coordinates.symm ⁻¹' {point : SpatialPoint | 0 < point 0} =
      HalfSpaceClassicalWeakForm.upper 0 := rfl
  have hspatial : IntegrableOn (spatialDivergence field) {point : SpatialPoint | 0 < point 0} volume := by
    rw [← hpreimage] at hintegrableComposition
    exact (hmeasure.integrableOn_comp_preimage coordinates.symm.toHomeomorph.measurableEmbedding).mp
      hintegrableComposition
  have hchange := hmeasure.setIntegral_preimage_emb coordinates.symm.toHomeomorph.measurableEmbedding
    (spatialDivergence field) {point : SpatialPoint | 0 < point 0}
  rw [hpreimage] at hchange
  exact ⟨hspatial, hchange.symm.trans
    ((setIntegral_congr_fun hmeasurable htrace).symm.trans hintegral)⟩

theorem integral_halfSpace_cutoff_identity
    (function source cutoff : SpatialPoint → ℝ) (flux : SpatialPoint → CartesianPoint)
    (hcutoff : ContDiff ℝ 2 cutoff) (hsupport : HasCompactSupport cutoff)
    (hfunction : ∀ point ∈ tsupport cutoff, 0 ≤ point 0 →
      ContDiffWithinAt ℝ 2 function (range (𝓡∂ 3)) point)
    (hflux : ∀ point ∈ tsupport cutoff, 0 ≤ point 0 →
      ContDiffWithinAt ℝ 1 flux (range (𝓡∂ 3)) point)
    (hzeroNormal : ∀ point ∈ tsupport cutoff, point 0 = 0 → flux point 0 = 0)
    (hequation : ∀ point ∈ tsupport cutoff, 0 < point 0 → spatialDivergence flux point = -source point) :
    let fluxVector := fun point => WithLp.toLp 2 (flux point)
    IntegrableOn (fun point =>
      cutoff point ^ 2 * ⟪fluxVector point, gradient function point⟫ +
        2 * cutoff point * function point * ⟪fluxVector point, gradient cutoff point⟫ -
        cutoff point ^ 2 * function point * source point)
      {point : SpatialPoint | 0 < point 0} volume ∧
      (∫ point in {point : SpatialPoint | 0 < point 0},
        cutoff point ^ 2 * ⟪fluxVector point, gradient function point⟫ +
          2 * cutoff point * function point * ⟪fluxVector point, gradient cutoff point⟫ -
          cutoff point ^ 2 * function point * source point) = 0 := by
  let field : SpatialPoint → CartesianPoint := fun point => (cutoff point ^ 2 * function point) • flux point
  have hfieldSupport : HasCompactSupport field := by
    have h := ((hsupport.mul_right (f' := cutoff)).mul_right (f' := function)).smul_right (f' := flux)
    convert h using 1
    funext point
    change (cutoff point ^ 2 * function point) • flux point =
      (cutoff point * cutoff point * function point) • flux point
    rw [pow_two]
  have hfield : ContDiffOn ℝ 1 field (range (𝓡∂ 3)) := by
    intro point hpoint
    have hnonnegative : 0 ≤ point 0 := by
      rw [range_modelWithCornersEuclideanHalfSpace] at hpoint
      exact hpoint
    by_cases hsupportPoint : point ∈ tsupport cutoff
    · exact ((((hcutoff.contDiffAt.pow 2).contDiffWithinAt).mul
        (hfunction point hsupportPoint hnonnegative)).of_le (by norm_num)).smul
          (hflux point hsupportPoint hnonnegative)
    · have hzero : cutoff =ᶠ[𝓝 point] 0 := notMem_tsupport_iff_eventuallyEq.mp hsupportPoint
      have hfieldZero : field =ᶠ[𝓝 point] 0 := by
        filter_upwards [hzero] with other hother
        simp only [field, hother, Pi.zero_apply, zero_pow two_ne_zero, zero_mul, zero_smul]
      exact contDiffWithinAt_const.congr_of_eventuallyEq_of_mem
        (hfieldZero.filter_mono nhdsWithin_le_nhds) hpoint
  have hnormal (point : SpatialPoint) (hpoint : point 0 = 0) : field point 0 = 0 := by
    by_cases hsupportPoint : point ∈ tsupport cutoff
    · simp only [field, Pi.smul_apply, smul_eq_mul, hzeroNormal point hsupportPoint hpoint, mul_zero]
    · simp only [field, image_eq_zero_of_notMem_tsupport hsupportPoint,
        zero_pow two_ne_zero, zero_mul, zero_smul, Pi.zero_apply]
  obtain ⟨hintegrable, hintegral⟩ := integral_spatialDivergence_halfSpace_eq_zero
    field hfieldSupport hfield hnormal
  have hidentity (point : SpatialPoint) (hpositive : point ∈ {point : SpatialPoint | 0 < point 0}) :
      spatialDivergence field point =
      cutoff point ^ 2 * ⟪WithLp.toLp 2 (flux point), gradient function point⟫ +
        2 * cutoff point * function point * ⟪WithLp.toLp 2 (flux point), gradient cutoff point⟫ -
        cutoff point ^ 2 * function point * source point := by
    by_cases hsupportPoint : point ∈ tsupport cutoff
    · have hregion := modelHalfSpace_mem_nhds_of_positive hpositive
      have hfunctionAt := ((hfunction point hsupportPoint hpositive.le).contDiffAt hregion).differentiableAt
        (by norm_num)
      have hfluxAt := ((hflux point hsupportPoint hpositive.le).contDiffAt hregion).differentiableAt one_ne_zero
      have htestAt : DifferentiableAt ℝ (fun other => cutoff other ^ 2 * function other) point :=
        ((hcutoff.differentiable (by norm_num) point).pow 2).mul hfunctionAt
      rw [spatialDivergence_smul htestAt hfluxAt, hequation point hsupportPoint hpositive]
      have hsum : (∑ index, partialDerivative index (fun other => cutoff other ^ 2 * function other) point *
          flux point index) =
          fderiv ℝ (fun other => cutoff other ^ 2 * function other) point (WithLp.toLp 2 (flux point)) := by
        rw [Elliptic.fderiv_eq_sum_partial]
        apply Finset.sum_congr rfl
        intro index _
        ring
      rw [hsum, cutoff_test_fderiv cutoff function point _
        (hcutoff.differentiable (by norm_num) point) hfunctionAt]
      ring
    · have hzero : cutoff =ᶠ[𝓝 point] 0 := notMem_tsupport_iff_eventuallyEq.mp hsupportPoint
      have hfieldZero : field =ᶠ[𝓝 point] 0 := by
        filter_upwards [hzero] with other hother
        simp only [field, hother, Pi.zero_apply, zero_pow two_ne_zero, zero_mul, zero_smul]
      unfold spatialDivergence
      rw [hfieldZero.fderiv_eq, fderiv_zero]
      simp only [image_eq_zero_of_notMem_tsupport hsupportPoint, zero_pow two_ne_zero,
        zero_mul, mul_zero, zero_add, sub_zero, zero_apply, Pi.zero_apply, Finset.sum_const_zero]
  have hmeasurable : MeasurableSet {point : SpatialPoint | 0 < point 0} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).measurableSet
  exact ⟨hintegrable.congr_fun hidentity hmeasurable,
    (setIntegral_congr_fun hmeasurable hidentity).symm.trans hintegral⟩

theorem integrableOn_upper_of_compact_cutoff_support
    (function cutoff : SpatialPoint → ℝ) (hsupport : HasCompactSupport cutoff)
    (hcontinuous : ContinuousOn function (tsupport cutoff ∩ range (𝓡∂ 3)))
    (hzero : ∀ point, point ∉ tsupport cutoff → function point = 0) :
    IntegrableOn function {point : SpatialPoint | 0 < point 0} volume := by
  have hcompact : IsCompact (tsupport cutoff ∩ range (𝓡∂ 3)) :=
    hsupport.inter_right (𝓡∂ 3).isClosed_range
  have hintegrable : IntegrableOn function (tsupport cutoff ∩ range (𝓡∂ 3)) volume :=
    hcontinuous.integrableOn_compact hcompact
  apply hintegrable.of_forall_sdiff_eq_zero
    (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).measurableSet
  intro point hpoint
  apply hzero
  intro hsupportPoint
  apply hpoint.2
  refine ⟨hsupportPoint, ?_⟩
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact hpoint.1.le

theorem halfSpace_scalar_cutoff_energy
    (function source cutoff : SpatialPoint → ℝ) (flux : SpatialPoint → CartesianPoint)
    (hcutoff : ContDiff ℝ 2 cutoff) (hsupport : HasCompactSupport cutoff)
    (hfunction : ∀ point ∈ tsupport cutoff, 0 ≤ point 0 →
      ContDiffWithinAt ℝ 2 function (range (𝓡∂ 3)) point)
    (hflux : ∀ point ∈ tsupport cutoff, 0 ≤ point 0 →
      ContDiffWithinAt ℝ 1 flux (range (𝓡∂ 3)) point)
    (hzeroNormal : ∀ point ∈ tsupport cutoff, point 0 = 0 → flux point 0 = 0)
    (hequation : ∀ point ∈ tsupport cutoff, 0 < point 0 → spatialDivergence flux point = -source point)
    (ellipticity driftBound fluxBound forcingBound : ℝ)
    (hellipticity : 0 < ellipticity) (hforcing : 0 ≤ forcingBound)
    (hcoefficients : ∀ point ∈ tsupport cutoff, 0 < point 0 →
      ellipticity * ‖gradient function point‖ ^ 2 ≤
        ⟪WithLp.toLp 2 (flux point), gradient function point⟫ ∧
      ‖WithLp.toLp 2 (flux point)‖ ≤ fluxBound * ‖gradient function point‖ ∧
      |source point| ≤ driftBound * ‖gradient function point‖ + forcingBound) :
    ellipticity / 2 * (∫ point in {point : SpatialPoint | 0 < point 0},
      cutoff point ^ 2 * ‖gradient function point‖ ^ 2) ≤
      (driftBound ^ 2 / ellipticity + 1 / 2) *
        (∫ point in {point : SpatialPoint | 0 < point 0}, cutoff point ^ 2 * function point ^ 2) +
      (4 * fluxBound ^ 2 / ellipticity) *
        (∫ point in {point : SpatialPoint | 0 < point 0}, function point ^ 2 * ‖gradient cutoff point‖ ^ 2) +
      (forcingBound ^ 2 / 2) * (∫ point in {point : SpatialPoint | 0 < point 0}, cutoff point ^ 2) := by
  let closedRegion := tsupport cutoff ∩ range (𝓡∂ 3)
  have hfunctionContinuous : ContinuousOn function closedRegion := by
    intro point hpoint
    have hnonnegative : 0 ≤ point 0 := by
      have h := hpoint.2
      rw [range_modelWithCornersEuclideanHalfSpace] at h
      exact h
    exact ((hfunction point hpoint.1 hnonnegative).continuousWithinAt).mono inter_subset_right
  have hgradientWithin : ContinuousOn (gradientWithin function (range (𝓡∂ 3))) closedRegion := by
    intro point hpoint
    have hnonnegative : 0 ≤ point 0 := by
      have h := hpoint.2
      rw [range_modelWithCornersEuclideanHalfSpace] at h
      exact h
    change ContinuousWithinAt (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderivWithin ℝ function (range (𝓡∂ 3)) other)) closedRegion point
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuousAt.comp_continuousWithinAt
      (((hfunction point hpoint.1 hnonnegative).continuousWithinAt_fderivWithin
        (𝓡∂ 3).uniqueDiffOn (by norm_num) hpoint.2).mono inter_subset_right)
  have hcutoffGradient : Continuous (gradient cutoff) :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp (hcutoff.continuous_fderiv (by norm_num))
  have henergyWithin : IntegrableOn (fun point =>
      cutoff point ^ 2 * ‖gradientWithin function (range (𝓡∂ 3)) point‖ ^ 2)
      {point : SpatialPoint | 0 < point 0} volume :=
    integrableOn_upper_of_compact_cutoff_support _ cutoff hsupport
      ((hcutoff.continuous.continuousOn.pow 2).mul (hgradientWithin.norm.pow 2)) (by
        intro point hpoint
        simp only [image_eq_zero_of_notMem_tsupport hpoint, zero_pow two_ne_zero, zero_mul])
  have henergy : IntegrableOn (fun point => cutoff point ^ 2 * ‖gradient function point‖ ^ 2)
      {point : SpatialPoint | 0 < point 0} volume := by
    apply henergyWithin.congr_fun _
      (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).measurableSet
    intro point hpoint
    simp only [gradientWithin, gradient, fderivWithin_of_mem_nhds (modelHalfSpace_mem_nhds_of_positive hpoint)]
  have hvalue : IntegrableOn (fun point => cutoff point ^ 2 * function point ^ 2)
      {point : SpatialPoint | 0 < point 0} volume :=
    integrableOn_upper_of_compact_cutoff_support _ cutoff hsupport
      ((hcutoff.continuous.continuousOn.pow 2).mul (hfunctionContinuous.pow 2)) (by
        intro point hpoint
        simp only [image_eq_zero_of_notMem_tsupport hpoint, zero_pow two_ne_zero, zero_mul])
  have hcutoffEnergy : IntegrableOn (fun point => function point ^ 2 * ‖gradient cutoff point‖ ^ 2)
      {point : SpatialPoint | 0 < point 0} volume :=
    integrableOn_upper_of_compact_cutoff_support _ cutoff hsupport
      ((hfunctionContinuous.pow 2).mul (hcutoffGradient.continuousOn.norm.pow 2)) (by
        intro point hpoint
        have hzero : gradient cutoff point = 0 := by
          rw [gradient, fderiv_of_notMem_tsupport ℝ hpoint, map_zero]
        simp only [hzero, norm_zero, zero_pow two_ne_zero, mul_zero])
  have hcutoffSquare : IntegrableOn (fun point => cutoff point ^ 2)
      {point : SpatialPoint | 0 < point 0} volume :=
    integrableOn_upper_of_compact_cutoff_support _ cutoff hsupport (hcutoff.continuous.continuousOn.pow 2) (by
      intro point hpoint
      simp only [image_eq_zero_of_notMem_tsupport hpoint, zero_pow two_ne_zero])
  obtain ⟨hdefect, htested⟩ := integral_halfSpace_cutoff_identity
    function source cutoff flux hcutoff hsupport hfunction hflux hzeroNormal hequation
  apply semilinear_energy_of_tested_identity
    (volume.restrict {point : SpatialPoint | 0 < point 0}) (gradient function) (gradient cutoff)
    (fun point => WithLp.toLp 2 (flux point)) cutoff function source hellipticity
    driftBound fluxBound forcingBound hforcing henergy hvalue hcutoffEnergy hcutoffSquare hdefect htested
  filter_upwards [ae_restrict_mem
    (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).measurableSet] with point hpoint hnonzero
  exact hcoefficients point (subset_tsupport cutoff hnonzero) hpoint

theorem halfSpace_coordinate_cutoff_energy
    (metric : TensorField) (function source cutoff : SpatialPoint → ℝ)
    (hcutoff : ContDiff ℝ 2 cutoff) (hsupport : HasCompactSupport cutoff)
    (hmetric : ∀ point ∈ tsupport cutoff, 0 ≤ point 0 →
      ContDiffWithinAt ℝ ∞ metric (range (𝓡∂ 3)) point)
    (hfunction : ∀ point ∈ tsupport cutoff, 0 ≤ point 0 →
      ContDiffWithinAt ℝ 2 function (range (𝓡∂ 3)) point)
    (hdet : ∀ point ∈ tsupport cutoff, 0 ≤ point 0 → 0 < (metric point).det)
    (hsymmetric : ∀ point row column, metric point row column = metric point column row)
    (hmixed : ∀ point ∈ tsupport cutoff, point 0 = 0 → ∀ index, index ≠ 0 →
      (metric point)⁻¹ 0 index = 0)
    (hnormal : ∀ point ∈ tsupport cutoff, point 0 = 0 →
      partialDerivativeWithin (range (𝓡∂ 3)) 0 function point = 0)
    (hequation : ∀ point ∈ tsupport cutoff, 0 < point 0 →
      -coordinateLaplacian metric function point = source point)
    (ellipticity driftBound fluxBound forcingBound : ℝ)
    (hellipticity : 0 < ellipticity) (hforcing : 0 ≤ forcingBound)
    (helliptic : ∀ point ∈ tsupport cutoff, 0 < point 0 → ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤
        ⟪(Real.sqrt (metric point).det • coordinatePrincipal metric point) vector, vector⟫)
    (hfluxBound : ∀ point ∈ tsupport cutoff, 0 < point 0 →
      ‖Real.sqrt (metric point).det • coordinatePrincipal metric point‖ ≤ fluxBound)
    (hgrowth : ∀ point ∈ tsupport cutoff, 0 < point 0 →
      |Real.sqrt (metric point).det * source point| ≤
        driftBound * ‖gradient function point‖ + forcingBound) :
    ellipticity / 2 * (∫ point in {point : SpatialPoint | 0 < point 0},
      cutoff point ^ 2 * ‖gradient function point‖ ^ 2) ≤
      (driftBound ^ 2 / ellipticity + 1 / 2) *
        (∫ point in {point : SpatialPoint | 0 < point 0}, cutoff point ^ 2 * function point ^ 2) +
      (4 * fluxBound ^ 2 / ellipticity) *
        (∫ point in {point : SpatialPoint | 0 < point 0}, function point ^ 2 * ‖gradient cutoff point‖ ^ 2) +
      (forcingBound ^ 2 / 2) * (∫ point in {point : SpatialPoint | 0 < point 0}, cutoff point ^ 2) := by
  let flux := laplacianFluxVectorWithin metric (range (𝓡∂ 3)) function
  have hflux (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff) (hnonnegative : 0 ≤ point 0) :
      ContDiffWithinAt ℝ 1 flux (range (𝓡∂ 3)) point := by
    apply laplacianFluxVectorWithin_contDiffWithinAt_one
      (hmetric point hpoint hnonnegative) (hfunction point hpoint hnonnegative) (𝓡∂ 3).uniqueDiffOn
    · rwa [range_modelWithCornersEuclideanHalfSpace]
    · exact hdet point hpoint hnonnegative
  have hzero (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff) (hzero : point 0 = 0) :
      flux point 0 = 0 := by
    simp only [flux, laplacianFluxVectorWithin]
    apply Finset.sum_eq_zero
    intro index _
    by_cases hindex : index = 0
    · subst index
      rw [hnormal point hpoint hzero, mul_zero]
    · simp only [weightedInverseMetric, Matrix.smul_apply, smul_eq_mul,
        hmixed point hpoint hzero index hindex, mul_zero, zero_mul]
  have hdivergence (point : SpatialPoint) (hpoint : point ∈ tsupport cutoff) (hpositive : 0 < point 0) :
      spatialDivergence flux point = -(Real.sqrt (metric point).det * source point) := by
    have hregion := modelHalfSpace_mem_nhds_of_positive hpositive
    have hlocal : flux =ᶠ[𝓝 point] laplacianFluxVector metric function := by
      filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).mem_nhds hpositive]
        with other hother
      exact laplacianFluxVectorWithin_eq (modelHalfSpace_mem_nhds_of_positive hother)
    change spatialDivergence flux point = _
    unfold spatialDivergence
    rw [hlocal.fderiv_eq]
    change spatialDivergence (laplacianFluxVector metric function) point = _
    rw [spatialDivergence_laplacianFlux_two
      ((hmetric point hpoint hpositive.le).contDiffAt hregion)
      ((hfunction point hpoint hpositive.le).contDiffAt hregion)
      (hdet point hpoint hpositive.le) hsymmetric,
      ← hequation point hpoint hpositive]
    ring
  apply halfSpace_scalar_cutoff_energy function (fun point => Real.sqrt (metric point).det * source point)
    cutoff flux hcutoff hsupport hfunction hflux hzero hdivergence
    ellipticity driftBound fluxBound forcingBound hellipticity hforcing
  intro point hpoint hpositive
  have hfluxEq : WithLp.toLp 2 (flux point) =
      (Real.sqrt (metric point).det • coordinatePrincipal metric point) (gradient function point) := by
    ext index
    rw [PiLp.toLp_apply]
    change laplacianFluxVectorWithin metric (range (𝓡∂ 3)) function point index = _
    rw [laplacianFluxVectorWithin_eq (modelHalfSpace_mem_nhds_of_positive hpositive),
      laplacianFluxVector_eq_weightedPrincipal]
    rfl
  rw [hfluxEq]
  exact ⟨helliptic point hpoint hpositive _,
    ((Real.sqrt (metric point).det • coordinatePrincipal metric point).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hfluxBound point hpoint hpositive) (norm_nonneg _)),
    hgrowth point hpoint hpositive⟩

theorem halfSpace_weighted_source_L2_on_cutoff_one
    (source cutoff : SpatialPoint → ℝ) (gradientSize : SpatialPoint → ℝ)
    (hcutoff : Continuous cutoff) (hsupport : HasCompactSupport cutoff)
    (hsource : ContinuousOn source (tsupport cutoff ∩ range (𝓡∂ 3)))
    (driftBound forcingBound energyBound : ℝ)
    (hdrift : 0 ≤ driftBound) (hforcing : 0 ≤ forcingBound)
    (hgradientNonnegative : ∀ point ∈ tsupport cutoff, 0 < point 0 → 0 ≤ gradientSize point)
    (hgrowth : ∀ point ∈ tsupport cutoff, 0 < point 0 →
      |source point| ≤ driftBound * gradientSize point + forcingBound)
    (henergy : IntegrableOn (fun point => cutoff point ^ 2 * gradientSize point ^ 2)
      {point : SpatialPoint | 0 < point 0} volume)
    (henergyBound : (∫ point in {point : SpatialPoint | 0 < point 0},
      cutoff point ^ 2 * gradientSize point ^ 2) ≤ energyBound)
    (region : Set SpatialPoint) (hmeasurable : MeasurableSet region)
    (hregion : region ⊆ {point : SpatialPoint | 0 < point 0})
    (hone : ∀ point ∈ region, cutoff point = 1) :
    ∃ hsourceL2 : MemLp source 2 (volume.restrict region),
      ‖hsourceL2.toLp source‖ ^ 2 ≤
        2 * driftBound ^ 2 * energyBound +
          2 * forcingBound ^ 2 * (∫ point in {point : SpatialPoint | 0 < point 0}, cutoff point ^ 2) := by
  have hcutoffSquare : IntegrableOn (fun point => cutoff point ^ 2)
      {point : SpatialPoint | 0 < point 0} volume :=
    integrableOn_upper_of_compact_cutoff_support _ cutoff hsupport (hcutoff.continuousOn.pow 2) (by
      intro point hpoint
      simp only [image_eq_zero_of_notMem_tsupport hpoint, zero_pow two_ne_zero])
  have hsourceSquare : IntegrableOn (fun point => cutoff point ^ 2 * source point ^ 2)
      {point : SpatialPoint | 0 < point 0} volume :=
    integrableOn_upper_of_compact_cutoff_support _ cutoff hsupport
      ((hcutoff.continuousOn.pow 2).mul (hsource.pow 2)) (by
        intro point hpoint
        simp only [image_eq_zero_of_notMem_tsupport hpoint, zero_pow two_ne_zero, zero_mul])
  have hpointwise : ∀ᵐ point ∂(volume.restrict {point : SpatialPoint | 0 < point 0}),
      cutoff point ^ 2 * source point ^ 2 ≤
        2 * driftBound ^ 2 * (cutoff point ^ 2 * gradientSize point ^ 2) +
          2 * forcingBound ^ 2 * cutoff point ^ 2 := by
    filter_upwards [ae_restrict_mem
      (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).measurableSet] with point hpositive
    by_cases hpoint : point ∈ tsupport cutoff
    · have h := mul_le_mul_of_nonneg_left
        (source_square_le_of_linear_growth (source point) (gradientSize point) driftBound forcingBound
          (hgradientNonnegative point hpoint hpositive) hdrift hforcing (hgrowth point hpoint hpositive))
        (sq_nonneg (cutoff point))
      convert h using 1 <;> ring
    · simp only [image_eq_zero_of_notMem_tsupport hpoint, zero_pow two_ne_zero,
        zero_mul, mul_zero, zero_add, le_refl]
  have hintegral := integral_mono_ae hsourceSquare
    ((henergy.const_mul (2 * driftBound ^ 2)).add (hcutoffSquare.const_mul (2 * forcingBound ^ 2))) hpointwise
  rw [integral_add' (henergy.const_mul _) (hcutoffSquare.const_mul _)] at hintegral
  simp only [integral_const_mul] at hintegral
  have hregionSupport : region ⊆ tsupport cutoff := by
    intro point hpoint
    apply subset_tsupport cutoff
    change cutoff point ≠ 0
    rw [hone point hpoint]
    exact one_ne_zero
  have hsourceRegion : ContinuousOn source region := hsource.mono (by
    intro point hpoint
    refine ⟨hregionSupport hpoint, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (show 0 < point 0 from hregion hpoint).le)
  have hequal : (fun point => cutoff point ^ 2 * source point ^ 2) =ᵐ[volume.restrict region]
      (fun point => source point ^ 2) := by
    filter_upwards [ae_restrict_mem hmeasurable] with point hpoint
    simp only [hone point hpoint, one_pow, one_mul]
  have hsourceRegionSquare : IntegrableOn (fun point => source point ^ 2) region volume :=
    (hsourceSquare.mono_set hregion).congr hequal
  have hsourceL2 := (memLp_two_iff_integrable_sq (hsourceRegion.aestronglyMeasurable hmeasurable)).mpr
    hsourceRegionSquare
  refine ⟨hsourceL2, ?_⟩
  rw [lp_norm_sq_eq_integral_sq hsourceL2]
  calc
    _ = ∫ point in region, cutoff point ^ 2 * source point ^ 2 := (integral_congr_ae hequal).symm
    _ ≤ ∫ point in {point : SpatialPoint | 0 < point 0}, cutoff point ^ 2 * source point ^ 2 :=
      setIntegral_mono_set hsourceSquare (Eventually.of_forall fun point =>
        mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Eventually.of_forall fun point hpoint => hregion hpoint)
    _ ≤ 2 * driftBound ^ 2 * energyBound +
        2 * forcingBound ^ 2 * (∫ point in {point : SpatialPoint | 0 < point 0}, cutoff point ^ 2) :=
      hintegral.trans (add_le_add
        (mul_le_mul_of_nonneg_left henergyBound
          (show 0 ≤ (2 : ℝ) * driftBound ^ 2 from mul_nonneg (by norm_num) (sq_nonneg _))) le_rfl)

theorem exists_uniform_halfSpace_cutoff_energy_bound
    (cutoff : SpatialPoint → ℝ) (hcutoff : ContDiff ℝ 2 cutoff) (hsupport : HasCompactSupport cutoff)
    (ellipticity driftBound fluxBound forcingBound : ℝ)
    (hellipticity : 0 < ellipticity) (hforcing : 0 ≤ forcingBound) :
    ∃ constant ≥ (0 : ℝ), ∀ (function source : SpatialPoint → ℝ) (flux : SpatialPoint → CartesianPoint)
      (bound : ℝ), 0 ≤ bound →
      (∀ point ∈ tsupport cutoff, 0 ≤ point 0 →
        ContDiffWithinAt ℝ 2 function (range (𝓡∂ 3)) point) →
      (∀ point ∈ tsupport cutoff, 0 ≤ point 0 →
        ContDiffWithinAt ℝ 1 flux (range (𝓡∂ 3)) point) →
      (∀ point ∈ tsupport cutoff, point 0 = 0 → flux point 0 = 0) →
      (∀ point ∈ tsupport cutoff, 0 < point 0 → spatialDivergence flux point = -source point) →
      (∀ point ∈ tsupport cutoff, 0 < point 0 →
        ellipticity * ‖gradient function point‖ ^ 2 ≤
          ⟪WithLp.toLp 2 (flux point), gradient function point⟫ ∧
        ‖WithLp.toLp 2 (flux point)‖ ≤ fluxBound * ‖gradient function point‖ ∧
        |source point| ≤ driftBound * ‖gradient function point‖ + forcingBound) →
      (∀ point ∈ tsupport cutoff, 0 ≤ point 0 → |function point| ≤ bound) →
      (∫ point in {point : SpatialPoint | 0 < point 0}, cutoff point ^ 2 * ‖gradient function point‖ ^ 2) ≤
        constant * (1 + bound ^ 2) := by
  let upper : Set SpatialPoint := {point | 0 < point 0}
  let cutoffMass := ∫ point in upper, cutoff point ^ 2
  let gradientMass := ∫ point in upper, ‖gradient cutoff point‖ ^ 2
  let valueConstant := driftBound ^ 2 / ellipticity + 1 / 2
  let gradientConstant := 4 * fluxBound ^ 2 / ellipticity
  let forcingConstant := forcingBound ^ 2 / 2
  let numerator := valueConstant * cutoffMass + gradientConstant * gradientMass + forcingConstant * cutoffMass
  let constant := numerator / (ellipticity / 2)
  have hvalueConstant : 0 ≤ valueConstant := by dsimp only [valueConstant]; positivity
  have hgradientConstant : 0 ≤ gradientConstant := by dsimp only [gradientConstant]; positivity
  have hforcingConstant : 0 ≤ forcingConstant := by dsimp only [forcingConstant]; positivity
  have hcutoffMass : 0 ≤ cutoffMass := integral_nonneg fun point => sq_nonneg _
  have hgradientMass : 0 ≤ gradientMass := integral_nonneg fun point => sq_nonneg _
  have hnumerator : 0 ≤ numerator := add_nonneg
    (add_nonneg (mul_nonneg hvalueConstant hcutoffMass) (mul_nonneg hgradientConstant hgradientMass))
    (mul_nonneg hforcingConstant hcutoffMass)
  have hhalf : 0 < ellipticity / 2 := by positivity
  refine ⟨constant, div_nonneg hnumerator hhalf.le, ?_⟩
  intro function source flux bound hbound hfunction hflux hnormal hequation hcoefficients hvalueBound
  have hestimate := halfSpace_scalar_cutoff_energy function source cutoff flux hcutoff hsupport
    hfunction hflux hnormal hequation ellipticity driftBound fluxBound forcingBound hellipticity
    hforcing hcoefficients
  let compact := tsupport cutoff ∩ range (𝓡∂ 3)
  have hfunctionContinuous : ContinuousOn function compact := by
    intro point hpoint
    have hnonnegative : 0 ≤ point 0 := by
      have h := hpoint.2
      rw [range_modelWithCornersEuclideanHalfSpace] at h
      exact h
    exact ((hfunction point hpoint.1 hnonnegative).continuousWithinAt).mono inter_subset_right
  have hcutoffGradient : Continuous (gradient cutoff) :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp (hcutoff.continuous_fderiv (by norm_num))
  have hweightIntegral (weight : SpatialPoint → ℝ) (hweight : ContinuousOn weight compact)
      (hweightNonnegative : ∀ point, 0 ≤ weight point)
      (hweightZero : ∀ point, point ∉ tsupport cutoff → weight point = 0) :
      (∫ point in upper, weight point * function point ^ 2) ≤ bound ^ 2 * (∫ point in upper, weight point) := by
    have hweightIntegrable := integrableOn_upper_of_compact_cutoff_support weight cutoff hsupport hweight hweightZero
    have hproductIntegrable := integrableOn_upper_of_compact_cutoff_support
      (fun point => weight point * function point ^ 2) cutoff hsupport
      (hweight.mul (hfunctionContinuous.pow 2)) (by
        intro point hpoint
        rw [hweightZero point hpoint, zero_mul])
    have hpointwise : ∀ᵐ point ∂(volume.restrict upper),
        weight point * function point ^ 2 ≤ bound ^ 2 * weight point := by
      filter_upwards [ae_restrict_mem
        (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).measurableSet] with point hpositive
      by_cases hpoint : point ∈ tsupport cutoff
      · have hsquare : function point ^ 2 ≤ bound ^ 2 := by
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hbound).mpr
            (hvalueBound point hpoint hpositive.le)
        exact (mul_le_mul_of_nonneg_left hsquare (hweightNonnegative point)).trans_eq (mul_comm _ _)
      · simp only [hweightZero point hpoint, zero_mul, mul_zero, le_refl]
    have h := integral_mono_ae hproductIntegrable (hweightIntegrable.const_mul (bound ^ 2)) hpointwise
    simpa only [integral_const_mul] using h
  have hvalueIntegral := hweightIntegral (fun point => cutoff point ^ 2)
    (hcutoff.continuous.continuousOn.pow 2) (fun _ => sq_nonneg _) (by
      intro point hpoint
      simp only [image_eq_zero_of_notMem_tsupport hpoint, zero_pow two_ne_zero])
  have hgradientIntegral := hweightIntegral (fun point => ‖gradient cutoff point‖ ^ 2)
    (hcutoffGradient.continuousOn.norm.pow 2) (fun _ => sq_nonneg _) (by
      intro point hpoint
      rw [gradient, fderiv_of_notMem_tsupport ℝ hpoint, map_zero, norm_zero, zero_pow two_ne_zero])
  have hgradientIntegral' : (∫ point in upper, function point ^ 2 * ‖gradient cutoff point‖ ^ 2) ≤
      bound ^ 2 * gradientMass := by
    have hequal : (fun point => function point ^ 2 * ‖gradient cutoff point‖ ^ 2) =
        (fun point => ‖gradient cutoff point‖ ^ 2 * function point ^ 2) := by
      funext point
      exact mul_comm _ _
    rw [hequal]
    exact hgradientIntegral
  have hcombined : ellipticity / 2 *
      (∫ point in upper, cutoff point ^ 2 * ‖gradient function point‖ ^ 2) ≤
      (valueConstant * cutoffMass + gradientConstant * gradientMass) * bound ^ 2 +
        forcingConstant * cutoffMass := by
    calc
      _ ≤ valueConstant * (∫ point in upper, cutoff point ^ 2 * function point ^ 2) +
          gradientConstant * (∫ point in upper, function point ^ 2 * ‖gradient cutoff point‖ ^ 2) +
          forcingConstant * cutoffMass := hestimate
      _ ≤ valueConstant * (bound ^ 2 * cutoffMass) + gradientConstant * (bound ^ 2 * gradientMass) +
          forcingConstant * cutoffMass := add_le_add_left
        (add_le_add (mul_le_mul_of_nonneg_left hvalueIntegral hvalueConstant)
          (mul_le_mul_of_nonneg_left hgradientIntegral' hgradientConstant)) _
      _ = _ := by ring
  have htotal : (valueConstant * cutoffMass + gradientConstant * gradientMass) * bound ^ 2 +
      forcingConstant * cutoffMass ≤ numerator * (1 + bound ^ 2) := by
    dsimp only [numerator]
    nlinarith only [mul_nonneg hvalueConstant hcutoffMass, mul_nonneg hgradientConstant hgradientMass,
      mul_nonneg (mul_nonneg hforcingConstant hcutoffMass) (sq_nonneg bound)]
  calc
    _ ≤ numerator * (1 + bound ^ 2) / (ellipticity / 2) := (le_div_iff₀' hhalf).mpr (hcombined.trans htotal)
    _ = constant * (1 + bound ^ 2) := by dsimp only [constant]; ring

end JSPPenrose
