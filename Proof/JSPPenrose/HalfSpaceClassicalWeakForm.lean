module

public import JSPPenrose.CompactDivergence
public import JSPPenrose.NeumannReflection
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
The classical divergence theorem on a half-space with zero normal flux.
The first theorem works with an actual derivative in the open half-space
and its continuous extension to the closed half-space. The second theorem
applies it to a compactly supported test times a flux that is locally C1
within the closed half-space on the test support. Its divergence equation
is pointwise, and the tested weak identity is a conclusion.

-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.HalfSpaceClassicalWeakForm

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff

def upper (normal : SpatialIndex) : Set CartesianPoint := {point | 0 < point normal}

def closedUpper (normal : SpatialIndex) : Set CartesianPoint := {point | 0 ≤ point normal}

def derivativeTrace (derivative : CartesianPoint →L[ℝ] CartesianPoint) : ℝ :=
  ∑ index, derivative (Pi.single index 1) index

theorem isOpen_upper (normal : SpatialIndex) : IsOpen (upper normal) :=
  isOpen_lt continuous_const (continuous_apply normal)

theorem measurableSet_upper (normal : SpatialIndex) : MeasurableSet (upper normal) :=
  (isOpen_upper normal).measurableSet

theorem closedUpper_mem_nhds (normal : SpatialIndex) {point : CartesianPoint}
    (hpoint : point ∈ upper normal) : closedUpper normal ∈ 𝓝 point := by
  apply mem_of_superset ((isOpen_upper normal).mem_nhds hpoint)
  intro other hother
  change 0 ≤ other normal
  exact (show 0 < other normal from hother).le

theorem uniqueDiffOn_closedUpper (normal : SpatialIndex) :
    UniqueDiffOn ℝ (closedUpper normal) := by
  let height : CartesianPoint →L[ℝ] ℝ := ContinuousLinearMap.proj normal
  apply uniqueDiffOn_convex (convex_halfSpace_ge height.toLinearMap.isLinear 0)
  refine ⟨Pi.single normal 1, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact closedUpper_mem_nhds normal (by simp [upper])

theorem derivativeTrace_continuous :
    Continuous (derivativeTrace : (CartesianPoint →L[ℝ] CartesianPoint) → ℝ) := by
  apply continuous_finsetSum
  intro index _
  exact (continuous_apply index).comp (continuous_id.clm_apply continuous_const)

theorem integral_divergence_eq_zero_of_zero_normal
    (normal : SpatialIndex) (field : CartesianPoint → CartesianPoint)
    (derivative : CartesianPoint → CartesianPoint →L[ℝ] CartesianPoint)
    (hsupport : HasCompactSupport field)
    (hfield : ContinuousOn field (closedUpper normal))
    (hderivative : ContinuousOn derivative (closedUpper normal))
    (hactualDerivative : ∀ point ∈ upper normal, HasFDerivAt field (derivative point) point)
    (hzeroNormal : ∀ point, point normal = 0 → field point normal = 0) :
    IntegrableOn (fun point => derivativeTrace (derivative point)) (upper normal) volume ∧
      (∫ point in upper normal, derivativeTrace (derivative point)) = 0 := by
  obtain ⟨radius, hradius, hbound⟩ := hsupport.isBounded.exists_pos_norm_lt
  let lower : CartesianPoint := fun index => if index = normal then 0 else -radius
  let upperCorner : CartesianPoint := fun _ => radius
  let box : Set CartesianPoint := Icc lower upperCorner
  have hcoordinate (point : CartesianPoint) (hpoint : point ∈ tsupport field)
      (index : SpatialIndex) : |point index| < radius := by
    simpa only [Real.norm_eq_abs] using
      (norm_le_pi_norm point index).trans_lt (hbound point hpoint)
  have hboxClosed : box ⊆ closedUpper normal := by
    intro point hpoint
    have h := hpoint.1 normal
    simpa only [lower, closedUpper, ite_eq_left rfl, mem_ofPred_eq] using h
  have hsupportBox : tsupport field ∩ closedUpper normal ⊆ box := by
    intro point hpoint
    refine ⟨?_, ?_⟩
    · intro index
      by_cases hindex : index = normal
      · rw [hindex]
        simpa only [lower, ite_eq_left rfl] using (show 0 ≤ point normal from hpoint.2)
      · simpa only [lower, ite_eq_right hindex] using (abs_lt.mp (hcoordinate point hpoint.1 index)).1.le
    · intro index
      exact (abs_lt.mp (hcoordinate point hpoint.1 index)).2.le
  have hface (index : SpatialIndex) (value : ℝ) (hvalue : |value| = radius)
      (point : Fin 2 → ℝ) : field (index.insertNth value point) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hpoint
    have h := hcoordinate (index.insertNth value point) hpoint index
    simp only [Fin.insertNth_apply_same, hvalue, lt_self_iff_false] at h
  have htraceContinuous : ContinuousOn (fun point => derivativeTrace (derivative point)) box :=
    derivativeTrace_continuous.comp_continuousOn (hderivative.mono hboxClosed)
  have htraceIntegrable : IntegrableOn (fun point => derivativeTrace (derivative point)) box volume :=
    htraceContinuous.integrableOn_compact isCompact_Icc
  have hboxIntegral : (∫ point in box, derivativeTrace (derivative point)) = 0 := by
    have hdiv := integral_divergence_of_hasFDerivAt_off_countable (n := 2) lower upperCorner
      (by
        intro index
        dsimp only [lower, upperCorner]
        split_ifs <;> linarith)
      field derivative ∅ countable_empty (hfield.mono hboxClosed)
      (by
        intro point hpoint
        apply hactualDerivative point
        have h := (hpoint.1 normal (mem_univ normal)).1
        simpa only [lower, ite_eq_left rfl, upper, mem_ofPred_eq] using h)
      htraceIntegrable
    have hfront (index : SpatialIndex) :
        (∫ point in Icc (lower ∘ index.succAbove) (upperCorner ∘ index.succAbove),
          field (index.insertNth (upperCorner index) point) index) = 0 := by
      apply integral_eq_zero_of_ae
      exact Eventually.of_forall fun point => by
        change field (index.insertNth (upperCorner index) point) index = 0
        rw [hface index (upperCorner index) (by
          dsimp only [upperCorner]
          exact abs_of_pos hradius) point]
        rfl
    have hback (index : SpatialIndex) :
        (∫ point in Icc (lower ∘ index.succAbove) (upperCorner ∘ index.succAbove),
          field (index.insertNth (lower index) point) index) = 0 := by
      apply integral_eq_zero_of_ae
      refine Eventually.of_forall fun point => ?_
      change field (index.insertNth (lower index) point) index = 0
      by_cases hindex : index = normal
      · subst hindex
        apply hzeroNormal
        simp only [Fin.insertNth_apply_same, lower, ite_eq_left rfl]
      · rw [hface index (lower index) (by
          dsimp only [lower]
          rw [ite_eq_right hindex, abs_neg, abs_of_pos hradius]) point]
        rfl
    simpa only [box, derivativeTrace, hfront, hback, sub_self, Finset.sum_const_zero] using hdiv
  have htraceZero (point : CartesianPoint) (hpoint : point ∈ upper normal)
      (houtside : point ∉ box) : derivativeTrace (derivative point) = 0 := by
    have hnotSupport : point ∉ tsupport field := by
      intro hsupportPoint
      have hclosed : point ∈ closedUpper normal := by
        change 0 ≤ point normal
        exact (show 0 < point normal from hpoint).le
      exact houtside (hsupportBox ⟨hsupportPoint, hclosed⟩)
    have hzero : derivative point = 0 := by
      rw [← (hactualDerivative point hpoint).fderiv, fderiv_of_notMem_tsupport ℝ hnotSupport]
    simp only [hzero, derivativeTrace, zero_apply, Pi.zero_apply, Finset.sum_const_zero]
  have hsmallIntegrable := htraceIntegrable.mono_set
    (inter_subset_left : box ∩ upper normal ⊆ box)
  have hupperIntegrable :
      IntegrableOn (fun point => derivativeTrace (derivative point)) (upper normal) volume :=
    hsmallIntegrable.of_forall_sdiff_eq_zero (measurableSet_upper normal) (by
      intro point hpoint
      exact htraceZero point hpoint.1 (fun hbox => hpoint.2 ⟨hbox, hpoint.1⟩))
  have hboxAE : (box ∩ upper normal : Set CartesianPoint) =ᵐ[volume] box := by
    have hfaces : (pi univ fun index => Ioo (lower index) (upperCorner index) : Set CartesianPoint)
        =ᵐ[volume] box := by
      simpa only [box, ← volume_pi] using
        (Measure.univ_pi_Ioo_ae_eq_Icc (μ := fun _ : SpatialIndex => (volume : Measure ℝ))
          (f := lower) (g := upperCorner))
    filter_upwards [hfaces.mem_iff] with point hfaceMembership
    constructor
    · exact fun h => h.1
    · intro hbox
      refine ⟨hbox, ?_⟩
      have hopen := hfaceMembership.mpr hbox
      have hnormal := (hopen normal (mem_univ normal)).1
      simpa only [lower, ite_eq_left rfl, upper, mem_ofPred_eq] using hnormal
  have hupperIntegral :
      (∫ point in upper normal, derivativeTrace (derivative point)) =
        ∫ point in box ∩ upper normal, derivativeTrace (derivative point) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_upper normal)
      inter_subset_right
    intro point hpoint
    exact htraceZero point hpoint.1 (fun hbox => hpoint.2 ⟨hbox, hpoint.1⟩)
  refine ⟨hupperIntegrable, ?_⟩
  rw [hupperIntegral, setIntegral_congr_set hboxAE]
  exact hboxIntegral

theorem integral_test_defect_eq_zero
    (normal : SpatialIndex) (flux : CartesianPoint → CartesianPoint)
    (source test : CartesianPoint → ℝ)
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (hflux : ∀ point ∈ tsupport test, point ∈ closedUpper normal →
      ContDiffWithinAt ℝ 1 flux (closedUpper normal) point)
    (hzeroNormal : ∀ point ∈ tsupport test, point normal = 0 → flux point normal = 0)
    (hequation : ∀ point ∈ tsupport test, point ∈ upper normal →
      cartesianDivergence flux point = -source point) :
    IntegrableOn (fun point =>
      (∑ index, fderiv ℝ test point (Pi.single index 1) * flux point index) -
        test point * source point) (upper normal) volume ∧
      (∫ point in upper normal,
        (∑ index, fderiv ℝ test point (Pi.single index 1) * flux point index) -
          test point * source point) = 0 := by
  let field : CartesianPoint → CartesianPoint := fun point => test point • flux point
  have hfieldSupport : HasCompactSupport field := hsupport.smul_right
  have hfieldRegular : ContDiffOn ℝ 1 field (closedUpper normal) := by
    intro point hpoint
    by_cases hsupportPoint : point ∈ tsupport test
    · exact htest.contDiffAt.contDiffWithinAt.smul (hflux point hsupportPoint hpoint)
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
  have hfieldNormal (point : CartesianPoint) (hpoint : point normal = 0) :
      field point normal = 0 := by
    by_cases hsupportPoint : point ∈ tsupport test
    · simp only [field, Pi.smul_apply, smul_eq_mul, hzeroNormal point hsupportPoint hpoint,
        mul_zero]
    · simp only [field, image_eq_zero_of_notMem_tsupport hsupportPoint, zero_smul, Pi.zero_apply]
  obtain ⟨hintegrable, hintegral⟩ := integral_divergence_eq_zero_of_zero_normal normal
    field derivative hfieldSupport hfieldRegular.continuousOn hderivativeContinuous
    hactualDerivative hfieldNormal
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
      have hproduct := (htest.differentiable one_ne_zero point).hasFDerivAt.smul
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
  refine ⟨hintegrable.congr_fun hdefect (measurableSet_upper normal), ?_⟩
  exact (setIntegral_congr_fun (measurableSet_upper normal) hdefect).symm.trans hintegral

theorem integral_test_eq_source
    (normal : SpatialIndex) (flux : CartesianPoint → CartesianPoint)
    (source test : CartesianPoint → ℝ)
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (hflux : ∀ point ∈ tsupport test, point ∈ closedUpper normal →
      ContDiffWithinAt ℝ 1 flux (closedUpper normal) point)
    (hzeroNormal : ∀ point ∈ tsupport test, point normal = 0 → flux point normal = 0)
    (hequation : ∀ point ∈ tsupport test, point ∈ upper normal →
      cartesianDivergence flux point = -source point) :
    IntegrableOn (fun point => ∑ index,
      fderiv ℝ test point (Pi.single index 1) * flux point index) (upper normal) volume ∧
    IntegrableOn (fun point => test point * source point) (upper normal) volume ∧
    (∫ point in upper normal,
      ∑ index, fderiv ℝ test point (Pi.single index 1) * flux point index) =
      ∫ point in upper normal, test point * source point := by
  let pairing : CartesianPoint → ℝ := fun point => ∑ index,
    fderiv ℝ test point (Pi.single index 1) * flux point index
  obtain ⟨hdefectIntegrable, hdefectIntegral⟩ := integral_test_defect_eq_zero
    normal flux source test htest hsupport hflux hzeroNormal hequation
  have hpairingRegular : ContinuousOn pairing (closedUpper normal) := by
    intro point hpoint
    by_cases hsupportPoint : point ∈ tsupport test
    · apply tendsto_finsetSum
      intro index _
      exact (((htest.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousAt.continuousWithinAt).mul
        ((continuous_apply index).continuousAt.comp_continuousWithinAt
          (hflux point hsupportPoint hpoint).continuousWithinAt)
    · have hzeroTest : test =ᶠ[𝓝 point] 0 := notMem_tsupport_iff_eventuallyEq.mp hsupportPoint
      have hpairingZero : pairing =ᶠ[𝓝 point] 0 := by
        filter_upwards [hzeroTest.eventuallyEq_nhds] with other hother
        simp only [pairing, hother.fderiv_eq, fderiv_zero, zero_apply, zero_mul,
          Finset.sum_const_zero, Pi.zero_apply]
      exact hpairingZero.continuousAt.continuousWithinAt
  have hpairingSupport : Function.support pairing ⊆ tsupport test := by
    intro point hpoint
    by_contra houtside
    apply hpoint
    simp only [pairing, fderiv_of_notMem_tsupport ℝ houtside, zero_apply, zero_mul,
      Finset.sum_const_zero]
  have hcompact : IsCompact (tsupport test ∩ closedUpper normal) :=
    hsupport.inter_right (isClosed_le continuous_const (continuous_apply normal))
  have hpairingCompact : IntegrableOn pairing (tsupport test ∩ closedUpper normal) volume :=
    (hpairingRegular.mono inter_subset_right).integrableOn_compact hcompact
  have hpairingIntegrable : IntegrableOn pairing (upper normal) volume :=
    hpairingCompact.of_forall_sdiff_eq_zero (measurableSet_upper normal) (by
      intro point hpoint
      by_contra hnonzero
      have hclosed : point ∈ closedUpper normal := by
        change 0 ≤ point normal
        exact (show 0 < point normal from hpoint.1).le
      exact hpoint.2 ⟨hpairingSupport hnonzero, hclosed⟩)
  have hsourceIntegrable : IntegrableOn (fun point => test point * source point)
      (upper normal) volume := by
    have h := hpairingIntegrable.sub hdefectIntegrable
    convert h using 1
    funext point
    dsimp only [Pi.sub_apply, pairing]
    ring
  refine ⟨hpairingIntegrable, hsourceIntegrable, ?_⟩
  have hzero := hdefectIntegral
  rw [integral_sub hpairingIntegrable hsourceIntegrable] at hzero
  exact sub_eq_zero.mp hzero

def cartesianCoordinates : SpatialPoint ≃L[ℝ] CartesianPoint :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : SpatialIndex => ℝ)

theorem spatial_test_defect_eq_zero
    (normal : SpatialIndex) (flux : SpatialPoint → CartesianPoint)
    (source test : SpatialPoint → ℝ)
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (hflux : ∀ point ∈ tsupport test, 0 ≤ point normal →
      ContDiffWithinAt ℝ 1 flux {other | 0 ≤ other normal} point)
    (hzeroNormal : ∀ point ∈ tsupport test, point normal = 0 → flux point normal = 0)
    (hequation : ∀ point ∈ tsupport test, 0 < point normal →
      spatialDivergence flux point = -source point) :
    IntegrableOn (fun point =>
      (∑ index, partialDerivative index test point * flux point index) -
        test point * source point) {point | 0 < point normal} volume ∧
      (∫ point in {point : SpatialPoint | 0 < point normal},
        (∑ index, partialDerivative index test point * flux point index) -
          test point * source point) = 0 := by
  let coordinates := cartesianCoordinates
  let cartesianFlux : CartesianPoint → CartesianPoint := flux ∘ coordinates.symm
  let cartesianTest : CartesianPoint → ℝ := test ∘ coordinates.symm
  let cartesianSource : CartesianPoint → ℝ := source ∘ coordinates.symm
  have htestCartesian : ContDiff ℝ 1 cartesianTest := htest.comp coordinates.symm.contDiff
  have hsupportCartesian : HasCompactSupport cartesianTest :=
    hsupport.comp_homeomorph coordinates.symm.toHomeomorph
  have hsupportImage {point : CartesianPoint} (hpoint : point ∈ tsupport cartesianTest) :
      coordinates.symm point ∈ tsupport test := by
    change point ∈ tsupport (test ∘ coordinates.symm.toHomeomorph) at hpoint
    rw [tsupport_comp_eq_preimage test coordinates.symm.toHomeomorph] at hpoint
    exact hpoint
  have hmaps : MapsTo coordinates.symm (closedUpper normal)
      {point : SpatialPoint | 0 ≤ point normal} := by
    intro point hpoint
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
  obtain ⟨hintegrable, hintegral⟩ := integral_test_defect_eq_zero normal cartesianFlux
    cartesianSource cartesianTest htestCartesian hsupportCartesian hfluxCartesian
    (fun point hpoint hzero => hzeroNormal (coordinates.symm point) (hsupportImage hpoint) hzero)
    hcartesianEquation
  let defect : SpatialPoint → ℝ := fun point =>
    (∑ index, partialDerivative index test point * flux point index) - test point * source point
  have htestDerivative (point : CartesianPoint) :
      fderiv ℝ cartesianTest point =
        (fderiv ℝ test (coordinates.symm point)).comp coordinates.symm.toContinuousLinearMap :=
    ((htest.differentiable one_ne_zero _).hasFDerivAt.comp point coordinates.symm.hasFDerivAt).fderiv
  have hdefectCartesian :
      (fun point => (∑ index, fderiv ℝ cartesianTest point (Pi.single index 1) * cartesianFlux point index) -
        cartesianTest point * cartesianSource point) = defect ∘ coordinates.symm := by
    funext point
    simp only [htestDerivative, ContinuousLinearMap.comp_apply,
      cartesianFlux, cartesianTest, cartesianSource, defect, Function.comp_apply,
      partialDerivative]
    congr 1
  have hmeasure : MeasurePreserving coordinates.symm volume volume :=
    PiLp.volume_preserving_toLp SpatialIndex
  have hpreimage : coordinates.symm ⁻¹' {point : SpatialPoint | 0 < point normal} = upper normal := rfl
  have hintegrableSpatial : IntegrableOn defect {point : SpatialPoint | 0 < point normal} volume := by
    rw [hdefectCartesian] at hintegrable
    rw [← hpreimage] at hintegrable
    exact (hmeasure.integrableOn_comp_preimage coordinates.symm.toHomeomorph.measurableEmbedding).mp
      hintegrable
  have hchange := hmeasure.setIntegral_preimage_emb
    coordinates.symm.toHomeomorph.measurableEmbedding defect {point : SpatialPoint | 0 < point normal}
  rw [hpreimage] at hchange
  change (∫ point in upper normal, (defect ∘ coordinates.symm) point) =
    ∫ point in {point : SpatialPoint | 0 < point normal}, defect point at hchange
  rw [← hdefectCartesian] at hchange
  exact ⟨hintegrableSpatial, hchange.symm.trans hintegral⟩

end

end JSPPenrose.HalfSpaceClassicalWeakForm
