module

public import JSPPenrose.HalfSpaceClassicalWeakForm
public import JSPPenrose.ShearedScalarWeakForm

/-!
Compactly supported integration by parts on a half-space with its actual
normal flux. The outward Euclidean normal of the upper half-space is
minus the coordinate normal, fixing the sign of the boundary integral.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.HalfSpaceClassicalWeakForm

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff

def spatialBoundaryPoint (normal : SpatialIndex) (point : Fin 2 → ℝ) : SpatialPoint :=
  cartesianCoordinates.symm (normal.insertNth 0 point)

@[simp] theorem spatialBoundaryPoint_normal (normal : SpatialIndex) (point : Fin 2 → ℝ) :
    spatialBoundaryPoint normal point normal = 0 := by
  change Fin.insertNth (α := fun _ : SpatialIndex => ℝ) normal 0 point normal = 0
  exact Fin.insertNth_apply_same (α := fun _ : SpatialIndex => ℝ) normal 0 point

theorem integral_divergence_eq_boundary_flux
    (normal : SpatialIndex) (field : CartesianPoint → CartesianPoint)
    (derivative : CartesianPoint → CartesianPoint →L[ℝ] CartesianPoint)
    (hsupport : HasCompactSupport field)
    (hfield : ContinuousOn field (closedUpper normal))
    (hderivative : ContinuousOn derivative (closedUpper normal))
    (hactualDerivative : ∀ point ∈ upper normal, HasFDerivAt field (derivative point) point) :
    IntegrableOn (fun point => derivativeTrace (derivative point)) (upper normal) volume ∧
      Integrable (fun point : Fin 2 → ℝ => field (normal.insertNth 0 point) normal) volume ∧
      (∫ point in upper normal, derivativeTrace (derivative point)) =
        -(∫ point : Fin 2 → ℝ, field (normal.insertNth 0 point) normal) := by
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
  let faceBox : Set (Fin 2 → ℝ) :=
    Icc (lower ∘ normal.succAbove) (upperCorner ∘ normal.succAbove)
  let normalFlux : (Fin 2 → ℝ) → ℝ := fun point => field (normal.insertNth 0 point) normal
  have hinsertion : Continuous (fun point : Fin 2 → ℝ =>
      Fin.insertNth (α := fun _ : SpatialIndex => ℝ) normal 0 point) :=
    Continuous.finInsertNth (A := fun _ : SpatialIndex => ℝ) normal
      (continuous_const : Continuous (fun _ : Fin 2 → ℝ => (0 : ℝ))) continuous_id
  have hfieldPlane : Continuous (fun point : Fin 2 → ℝ => field (normal.insertNth 0 point)) := by
    apply hfield.comp_continuous hinsertion
    intro point
    change 0 ≤ Fin.insertNth (α := fun _ : SpatialIndex => ℝ) normal (0 : ℝ) point normal
    simp only [Fin.insertNth_apply_same, le_refl]
  have hnormalFluxContinuous : Continuous normalFlux :=
    (continuous_apply normal).comp hfieldPlane
  have hnormalFluxZero (point : Fin 2 → ℝ) (hpoint : point ∉ faceBox) : normalFlux point = 0 := by
    have houtside : normal.insertNth (0 : ℝ) point ∉ tsupport field := by
      intro hsupportPoint
      apply hpoint
      refine ⟨?_, ?_⟩
      · intro index
        have h := (abs_lt.mp (hcoordinate (normal.insertNth 0 point) hsupportPoint
          (normal.succAbove index))).1.le
        simpa only [Function.comp_apply, lower, ite_eq_right (normal.succAbove_ne index),
          Fin.insertNth_apply_succAbove] using h
      · intro index
        have h := (abs_lt.mp (hcoordinate (normal.insertNth 0 point) hsupportPoint
          (normal.succAbove index))).2.le
        simpa only [Function.comp_apply, upperCorner, Fin.insertNth_apply_succAbove] using h
    simp only [normalFlux, image_eq_zero_of_notMem_tsupport houtside, Pi.zero_apply]
  have hnormalFluxBox : IntegrableOn normalFlux faceBox volume :=
    hnormalFluxContinuous.continuousOn.integrableOn_compact isCompact_Icc
  have hnormalFluxIntegrable : Integrable normalFlux volume :=
    hnormalFluxBox.integrable_of_forall_notMem_eq_zero hnormalFluxZero
  have hnormalFluxIntegral : (∫ point in faceBox, normalFlux point) = ∫ point, normalFlux point :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hnormalFluxZero
  have htraceContinuous : ContinuousOn (fun point => derivativeTrace (derivative point)) box :=
    derivativeTrace_continuous.comp_continuousOn (hderivative.mono hboxClosed)
  have htraceIntegrable : IntegrableOn (fun point => derivativeTrace (derivative point)) box volume :=
    htraceContinuous.integrableOn_compact isCompact_Icc
  have hboxIntegral : (∫ point in box, derivativeTrace (derivative point)) =
      -(∫ point, normalFlux point) := by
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
    have hback (index : SpatialIndex) (hindex : index ≠ normal) :
        (∫ point in Icc (lower ∘ index.succAbove) (upperCorner ∘ index.succAbove),
          field (index.insertNth (lower index) point) index) = 0 := by
      apply integral_eq_zero_of_ae
      refine Eventually.of_forall fun point => ?_
      change field (index.insertNth (lower index) point) index = 0
      rw [hface index (lower index) (by
        dsimp only [lower]
        rw [ite_eq_right hindex, abs_neg, abs_of_pos hradius]) point]
      rfl
    have hbackNormal :
        (∫ point in Icc (lower ∘ normal.succAbove) (upperCorner ∘ normal.succAbove),
          field (normal.insertNth (lower normal) point) normal) = ∫ point, normalFlux point := by
      simpa only [faceBox, normalFlux, lower, ite_eq_left rfl] using hnormalFluxIntegral
    calc
      (∫ point in box, derivativeTrace (derivative point)) =
          ∑ index, ((∫ point in Icc (lower ∘ index.succAbove) (upperCorner ∘ index.succAbove),
            field (index.insertNth (upperCorner index) point) index) -
            ∫ point in Icc (lower ∘ index.succAbove) (upperCorner ∘ index.succAbove),
              field (index.insertNth (lower index) point) index) := by
        simpa only [box, derivativeTrace] using hdiv
      _ = -(∫ point, normalFlux point) := by
        rw [Finset.sum_eq_single normal]
        · rw [hfront, hbackNormal, zero_sub]
        · intro index _ hindex
          rw [hfront, hback index hindex, sub_self]
        · intro hnot
          exact (hnot (Finset.mem_univ normal)).elim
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
  refine ⟨hupperIntegrable, hnormalFluxIntegrable, ?_⟩
  rw [hupperIntegral, setIntegral_congr_set hboxAE]
  exact hboxIntegral

theorem integral_test_defect_eq_boundary_flux
    (normal : SpatialIndex) (flux : CartesianPoint → CartesianPoint)
    (source test : CartesianPoint → ℝ)
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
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
  refine ⟨?_, hintegrable.congr_fun hdefect (measurableSet_upper normal), ?_⟩
  · simpa only [field, Pi.smul_apply, smul_eq_mul] using hboundaryIntegrable
  · simpa only [field, Pi.smul_apply, smul_eq_mul] using
      (setIntegral_congr_fun (measurableSet_upper normal) hdefect).symm.trans hintegral

theorem spatial_test_defect_eq_boundary_flux
    (normal : SpatialIndex) (flux : SpatialPoint → CartesianPoint)
    (source test : SpatialPoint → ℝ)
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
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
  obtain ⟨hboundaryIntegrable, hintegrable, hintegral⟩ := integral_test_defect_eq_boundary_flux normal
    cartesianFlux cartesianSource cartesianTest htestCartesian hsupportCartesian hfluxCartesian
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
  refine ⟨?_, hintegrableSpatial, ?_⟩
  · simpa only [cartesianTest, cartesianFlux, Function.comp_apply, coordinates,
      spatialBoundaryPoint] using hboundaryIntegrable
  · simpa only [cartesianTest, cartesianFlux, Function.comp_apply, coordinates,
      spatialBoundaryPoint] using hchange.symm.trans hintegral


end JSPPenrose.HalfSpaceClassicalWeakForm

namespace JSPPenrose

open Filter Manifold Matrix MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

theorem integral_halfSpace_coordinate_equation_with_flux
    (metric : TensorField) (function source test : SpatialPoint → ℝ)
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (hmetric : ∀ point ∈ tsupport test, 0 ≤ point 0 →
      ContDiffWithinAt ℝ ∞ metric (range (𝓡∂ 3)) point)
    (hfunction : ∀ point ∈ tsupport test, 0 ≤ point 0 →
      ContDiffWithinAt ℝ 2 function (range (𝓡∂ 3)) point)
    (hdet : ∀ point ∈ tsupport test, 0 ≤ point 0 → 0 < (metric point).det)
    (hsymmetric : ∀ point row column, metric point row column = metric point column row)
    (hequation : ∀ point ∈ tsupport test, 0 < point 0 →
      -coordinateLaplacian metric function point = source point) :
    Integrable (fun point : Fin 2 → ℝ =>
      test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) *
        laplacianFluxVectorWithin metric (range (𝓡∂ 3)) function
          (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) 0) volume ∧
    IntegrableOn (fun point =>
      (∑ index, partialDerivative index test point *
        laplacianFluxVectorWithin metric (range (𝓡∂ 3)) function point index) -
        test point * (Real.sqrt (metric point).det * source point))
      {point : SpatialPoint | 0 < point 0} volume ∧
      (∫ point in {point : SpatialPoint | 0 < point 0},
        (∑ index, partialDerivative index test point *
          laplacianFluxVectorWithin metric (range (𝓡∂ 3)) function point index) -
          test point * (Real.sqrt (metric point).det * source point)) =
        -(∫ point : Fin 2 → ℝ,
          test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) *
            laplacianFluxVectorWithin metric (range (𝓡∂ 3)) function
              (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) 0) := by
  apply HalfSpaceClassicalWeakForm.spatial_test_defect_eq_boundary_flux 0
    (laplacianFluxVectorWithin metric (range (𝓡∂ 3)) function)
    (fun point => Real.sqrt (metric point).det * source point) test htest hsupport
  · intro point hpoint hnonnegative
    have hregion : point ∈ range (𝓡∂ 3) := by
      rwa [range_modelWithCornersEuclideanHalfSpace]
    simpa only [range_modelWithCornersEuclideanHalfSpace] using
      laplacianFluxVectorWithin_contDiffWithinAt_one
        (hmetric point hpoint hnonnegative) (hfunction point hpoint hnonnegative)
        (𝓡∂ 3).uniqueDiffOn hregion (hdet point hpoint hnonnegative)
  · intro point hpoint hpositive
    have hregion := modelHalfSpace_mem_nhds_of_positive hpositive
    have hopen : IsOpen {other : SpatialPoint | 0 < other 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous
    have hflux : laplacianFluxVectorWithin metric (range (𝓡∂ 3)) function =ᶠ[𝓝 point]
        laplacianFluxVector metric function := by
      filter_upwards [hopen.mem_nhds hpositive] with other hother
      exact laplacianFluxVectorWithin_eq (modelHalfSpace_mem_nhds_of_positive hother)
    have hdivergence :
        spatialDivergence (laplacianFluxVectorWithin metric (range (𝓡∂ 3)) function) point =
          spatialDivergence (laplacianFluxVector metric function) point := by
      unfold spatialDivergence
      rw [hflux.fderiv_eq]
    rw [hdivergence, spatialDivergence_laplacianFlux_two
      ((hmetric point hpoint hpositive.le).contDiffAt hregion)
      ((hfunction point hpoint hpositive.le).contDiffAt hregion)
      (hdet point hpoint hpositive.le) hsymmetric]
    rw [← hequation point hpoint hpositive]
    ring

theorem integral_halfSpace_coordinate_residual_with_flux
    (metric : TensorField) (function source test : SpatialPoint → ℝ)
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (hmetric : ∀ point ∈ tsupport test, 0 ≤ point 0 →
      ContDiffWithinAt ℝ ∞ metric (range (𝓡∂ 3)) point)
    (hfunction : ∀ point ∈ tsupport test, 0 ≤ point 0 →
      ContDiffWithinAt ℝ 2 function (range (𝓡∂ 3)) point)
    (hdet : ∀ point ∈ tsupport test, 0 ≤ point 0 → 0 < (metric point).det)
    (hsymmetric : ∀ point row column, metric point row column = metric point column row)
    (hequation : ∀ point ∈ tsupport test, 0 < point 0 →
      -coordinateLaplacian metric function point = source point) :
    Integrable (fun point : Fin 2 → ℝ =>
      test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) *
        laplacianFluxVectorWithin metric (range (𝓡∂ 3)) function
          (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) 0) volume ∧
    IntegrableOn (fun point =>
      (∑ column, (∑ row, weightedInverseMetric metric point column row *
        partialDerivative row function point) * partialDerivative column test point) -
        (Real.sqrt (metric point).det * source point) * test point)
      {point : SpatialPoint | 0 < point 0} volume ∧
      (∫ point in {point : SpatialPoint | 0 < point 0},
        (∑ column, (∑ row, weightedInverseMetric metric point column row *
          partialDerivative row function point) * partialDerivative column test point) -
          (Real.sqrt (metric point).det * source point) * test point) =
        -(∫ point : Fin 2 → ℝ,
          test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) *
            laplacianFluxVectorWithin metric (range (𝓡∂ 3)) function
              (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 point) 0) := by
  obtain ⟨hboundaryIntegrable, hintegrable, hintegral⟩ := integral_halfSpace_coordinate_equation_with_flux
    metric function source test htest hsupport hmetric hfunction hdet hsymmetric hequation
  have hequal (point : SpatialPoint) (hpoint : point ∈ {point : SpatialPoint | 0 < point 0}) :
      (∑ index, partialDerivative index test point *
        laplacianFluxVectorWithin metric (range (𝓡∂ 3)) function point index) -
        test point * (Real.sqrt (metric point).det * source point) =
      (∑ column, (∑ row, weightedInverseMetric metric point column row *
        partialDerivative row function point) * partialDerivative column test point) -
        (Real.sqrt (metric point).det * source point) * test point := by
    rw [laplacianFluxVectorWithin_eq (modelHalfSpace_mem_nhds_of_positive hpoint)]
    have hsum : (∑ index, partialDerivative index test point *
        laplacianFluxVector metric function point index) =
        ∑ index, laplacianFluxVector metric function point index *
          partialDerivative index test point := by
      apply Finset.sum_congr rfl
      intro index _
      exact mul_comm _ _
    rw [hsum]
    simp only [laplacianFluxVector]
    ring
  have hmeasurable : MeasurableSet {point : SpatialPoint | 0 < point 0} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).measurableSet
  exact ⟨hboundaryIntegrable, hintegrable.congr_fun hequal hmeasurable,
    (setIntegral_congr_fun hmeasurable hequal).symm.trans hintegral⟩

end JSPPenrose
