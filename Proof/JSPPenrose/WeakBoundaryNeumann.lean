module

public import JSPPenrose.HalfSpaceBoundaryFlux
public import JSPPenrose.ScalarEnergyEstimate
public import JSPPenrose.HalfSpaceWeakQuotient
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
A continuously differentiable flux satisfying the actual weak equation
on an open upper region has zero normal component on its flat face.
The interior divergence equation follows from compactly supported tests.
The half-space integration formula then identifies all boundary tests,
and a smooth ambient cutoff recovers the pointwise boundary value.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.HalfSpaceClassicalWeakForm

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Matrix.Norms.Elementwise
open JSPPenrose.NeumannReflection

theorem divergence_eq_of_local_weak_residual
    {region : Set SpatialPoint} (hregion : IsOpen region)
    (flux : SpatialPoint → CartesianPoint) (source : SpatialPoint → ℝ)
    (hflux : ContDiffOn ℝ 1 flux region)
    (hsource : ContinuousOn source region)
    (hweak : ∀ test : SpatialPoint → ℝ, IsTest region test →
      (∫ point in region,
        (∑ index, partialDerivative index test point * flux point index) -
          test point * source point) = 0) :
    ∀ point ∈ region, spatialDivergence flux point = -source point := by
  classical
  let residual : SpatialPoint → ℝ := fun point => spatialDivergence flux point + source point
  have hfluxAt (point : SpatialPoint) (hpoint : point ∈ region) :
      ContDiffAt ℝ 1 flux point := hflux.contDiffAt (hregion.mem_nhds hpoint)
  have hdivContinuous : ContinuousOn (spatialDivergence flux) region := by
    apply continuousOn_finsetSum
    intro index _
    exact (continuous_apply index).comp_continuousOn
      ((hflux.continuousOn_fderiv_of_isOpen hregion le_rfl).clm_apply continuousOn_const)
  have hresidualContinuous : ContinuousOn residual region := hdivContinuous.add hsource
  have htested : ∀ test : SpatialPoint → ℝ, ContDiff ℝ ∞ test →
      HasCompactSupport test → tsupport test ⊆ region →
        (∫ point, test point • residual point) = 0 := by
    intro test htest hsupport hsubset
    have htestZero (point : SpatialPoint) (hpoint : point ∉ tsupport test) : test point = 0 :=
      image_eq_zero_of_notMem_tsupport hpoint
    have hpartialZero (index : SpatialIndex) (point : SpatialPoint)
        (hpoint : point ∉ tsupport test) : partialDerivative index test point = 0 := by
      simp only [partialDerivative, fderiv_of_notMem_tsupport ℝ hpoint,
        ContinuousLinearMap.zero_apply]
    have htestPartial (index : SpatialIndex) : Continuous (partialDerivative index test) :=
      (htest.continuous_fderiv (by simp)).clm_apply continuous_const
    have hpairTerm : Integrable (fun point =>
        ∑ index, partialDerivative index test point * flux point index) :=
      integrable_of_tsupport_subset_compact _ (tsupport test) hsupport
        (by
          apply continuousOn_finsetSum
          intro index _
          exact (htestPartial index).continuousOn.mul
            ((continuous_apply index).comp_continuousOn (hflux.continuousOn.mono hsubset)))
        (by
          intro point hpoint
          by_contra houtside
          apply hpoint
          simp only [hpartialZero _ point houtside, zero_mul, Finset.sum_const_zero])
    have hsourceTerm : Integrable (fun point => test point * source point) :=
      integrable_of_tsupport_subset_compact _ (tsupport test) hsupport
        (htest.continuous.continuousOn.mul (hsource.mono hsubset))
        (by
          intro point hpoint
          by_contra houtside
          apply hpoint
          simp only [htestZero point houtside, zero_mul])
    have hdivTerm : Integrable (fun point => test point * spatialDivergence flux point) :=
      integrable_of_tsupport_subset_compact _ (tsupport test) hsupport
        (htest.continuous.continuousOn.mul (hdivContinuous.mono hsubset))
        (by
          intro point hpoint
          by_contra houtside
          apply hpoint
          simp only [htestZero point houtside, zero_mul])
    have hweakGlobal : (∫ point,
        (∑ index, partialDerivative index test point * flux point index) -
          test point * source point) = 0 := by
      have hlocalize : (∫ point in region,
          (∑ index, partialDerivative index test point * flux point index) -
            test point * source point) =
          ∫ point, (∑ index, partialDerivative index test point * flux point index) -
            test point * source point := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hpoint
        have houtside : point ∉ tsupport test := fun h => hpoint (hsubset h)
        simp only [hpartialZero _ point houtside, zero_mul, Finset.sum_const_zero,
          htestZero point houtside, sub_zero]
      rw [← hlocalize]
      exact hweak test ⟨htest, hsupport, hsubset⟩
    rw [integral_sub hpairTerm hsourceTerm] at hweakGlobal
    have hparts := integral_spatial_integrationByParts_of_support
      (htest.of_le (by simp)) (fun point hpoint => hfluxAt point (hsubset hpoint)) hsupport
    rw [integral_add hpairTerm hdivTerm] at hparts
    have hresidualIntegral : (∫ point, test point • residual point) =
        (∫ point, test point * spatialDivergence flux point) +
          (∫ point, test point * source point) := by
      have hequal : (fun point => test point • residual point) =
          fun point => test point * spatialDivergence flux point + test point * source point := by
        funext point
        simp only [residual, smul_eq_mul, mul_add]
      rw [hequal, integral_add hdivTerm hsourceTerm]
    rw [hresidualIntegral]
    linarith
  have hzero := hregion.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hresidualContinuous.locallyIntegrableOn hregion.measurableSet) htested
  have hzeroRestricted : residual =ᵐ[volume.restrict region] fun _ => 0 :=
    (ae_restrict_iff' hregion.measurableSet).mpr hzero
  have hpointwise := MeasureTheory.Measure.eqOn_open_of_ae_eq hzeroRestricted hregion
    hresidualContinuous continuousOn_const
  intro point hpoint
  have hvalue := hpointwise hpoint
  change spatialDivergence flux point + source point = 0 at hvalue
  linarith

theorem face_eq_zero_of_test_annihilation
    (normal : SpatialIndex) {region : Set SpatialPoint} (hregion : IsOpen region)
    (function : SpatialPoint → ℝ)
    (htrace : ContinuousOn (fun point : Fin 2 → ℝ =>
      function (spatialBoundaryPoint normal point))
      (spatialBoundaryPoint normal ⁻¹' region))
    (htested : ∀ test : SpatialPoint → ℝ, IsTest region test →
      (∫ point : Fin 2 → ℝ, test (spatialBoundaryPoint normal point) *
        function (spatialBoundaryPoint normal point)) = 0) :
    ∀ point ∈ region, point normal = 0 → function point = 0 := by
  classical
  let face := spatialBoundaryPoint normal
  let projection : SpatialPoint →L[ℝ] (Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun index => EuclideanSpace.proj (normal.succAbove index)
  have hface : Continuous face := by
    apply cartesianCoordinates.symm.continuous.comp
    exact Continuous.finInsertNth (A := fun _ : SpatialIndex => ℝ) normal
      (continuous_const : Continuous (fun _ : Fin 2 → ℝ => (0 : ℝ))) continuous_id
  have hprojection (point : Fin 2 → ℝ) : projection (face point) = point := by
    ext index
    change Fin.insertNth (α := fun _ : SpatialIndex => ℝ) normal 0 point
      (normal.succAbove index) = point index
    exact Fin.insertNth_apply_succAbove (α := fun _ : SpatialIndex => ℝ) normal 0 point index
  intro point hpoint hnormal
  obtain ⟨cutoff, hsupportRegion, hcompact, hcutoff, _hrange, hone⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hregion.mem_nhds hpoint)
  let localized : (Fin 2 → ℝ) → ℝ := fun other => cutoff (face other) * function (face other)
  have hlocalized : Continuous localized := by
    rw [continuous_iff_continuousAt]
    intro other
    by_cases hother : face other ∈ tsupport cutoff
    · have hinRegion : other ∈ face ⁻¹' region := hsupportRegion hother
      have htraceAt : ContinuousAt (fun value => function (face value)) other :=
        (htrace other hinRegion).continuousAt ((hregion.preimage hface).mem_nhds hinRegion)
      exact ((hcutoff.continuous.comp hface).continuousAt).mul htraceAt
    · have hzero : cutoff ∘ face =ᶠ[𝓝 other] (fun _ : Fin 2 → ℝ => 0) :=
        (notMem_tsupport_iff_eventuallyEq.mp hother).comp_tendsto hface.continuousAt
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hzero] with value hvalue
      change cutoff (face value) * function (face value) = 0
      rw [show cutoff (face value) = 0 from hvalue, zero_mul]
  have hannihilation : ∀ test : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ test →
      HasCompactSupport test → (∫ other, test other • localized other) = 0 := by
    intro test htest _hsupport
    let extension : SpatialPoint → ℝ := fun value => cutoff value * test (projection value)
    have hextension : IsTest region extension :=
      ⟨hcutoff.mul (htest.comp projection.contDiff), hcompact.mul_right,
        tsupport_mul_subset_left.trans hsupportRegion⟩
    have hzero := htested extension hextension
    calc
      (∫ other, test other • localized other) =
          ∫ other, extension (face other) * function (face other) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun other => by
          change test other * (cutoff (face other) * function (face other)) =
            (cutoff (face other) * test (projection (face other))) * function (face other)
          rw [hprojection]
          ring
      _ = 0 := hzero
  have hzeroAE : localized =ᵐ[volume] fun _ => 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hlocalized.locallyIntegrable (μ := volume)) hannihilation
  have hzeroPointwise : localized = fun _ => 0 :=
    MeasureTheory.Measure.eq_of_ae_eq hzeroAE hlocalized continuous_const
  have hfaceProjection : face (projection point) = point := by
    apply cartesianCoordinates.injective
    change Fin.insertNth (α := fun _ : SpatialIndex => ℝ) normal 0
      (fun index => point (normal.succAbove index)) = (fun index => point index)
    exact Fin.insertNth_eq_iff.mpr ⟨hnormal.symm, rfl⟩
  have hvalue := congrFun hzeroPointwise (projection point)
  change cutoff (face (projection point)) * function (face (projection point)) = 0 at hvalue
  rwa [hfaceProjection, hone, one_mul] at hvalue

theorem normal_flux_eq_zero_of_local_weak_equation
    (normal : SpatialIndex) {region : Set SpatialPoint} (hregion : IsOpen region)
    (flux : SpatialPoint → CartesianPoint) (source : SpatialPoint → ℝ)
    (hflux : ∀ point ∈ region, 0 ≤ point normal →
      ContDiffWithinAt ℝ 1 flux {other | 0 ≤ other normal} point)
    (hsource : ContinuousOn source (region ∩ {point | 0 < point normal}))
    (hweak : ∀ test : SpatialPoint → ℝ, IsTest region test →
      (∫ point in region ∩ {point | 0 < point normal},
        (∑ index, partialDerivative index test point * flux point index) -
          test point * source point) = 0) :
    ∀ point ∈ region, point normal = 0 → flux point normal = 0 := by
  classical
  let upperRegion := region ∩ {point : SpatialPoint | 0 < point normal}
  have hopen : IsOpen upperRegion := hregion.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous)
  have hfluxUpper : ContDiffOn ℝ 1 flux upperRegion := by
    intro point hpoint
    have hneighborhood : {other : SpatialPoint | 0 ≤ other normal} ∈ 𝓝 point :=
      mem_of_superset
        ((isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous).mem_nhds hpoint.2)
        (fun _ h => h.le)
    exact ((hflux point hpoint.1 hpoint.2.le).contDiffAt hneighborhood).contDiffWithinAt
  have hinterior := divergence_eq_of_local_weak_residual hopen flux source hfluxUpper hsource
    (fun test htest => hweak test ⟨htest.1, htest.2.1, htest.2.2.trans inter_subset_left⟩)
  have hface : Continuous (spatialBoundaryPoint normal) := by
    apply cartesianCoordinates.symm.continuous.comp
    exact Continuous.finInsertNth (A := fun _ : SpatialIndex => ℝ) normal
      (continuous_const : Continuous (fun _ : Fin 2 → ℝ => (0 : ℝ))) continuous_id
  have htrace : ContinuousOn (fun point : Fin 2 → ℝ =>
      flux (spatialBoundaryPoint normal point) normal)
      (spatialBoundaryPoint normal ⁻¹' region) := by
    intro point hpoint
    have hnonnegative : 0 ≤ spatialBoundaryPoint normal point normal := by
      simp only [spatialBoundaryPoint_normal, le_refl]
    have hwithin := (hflux (spatialBoundaryPoint normal point) hpoint hnonnegative).continuousWithinAt
    have hmaps : Tendsto (spatialBoundaryPoint normal) (𝓝 point)
        (𝓝[{other : SpatialPoint | 0 ≤ other normal}] spatialBoundaryPoint normal point) :=
      tendsto_nhdsWithin_iff.mpr ⟨hface.continuousAt,
        Eventually.of_forall fun _ => by simp only [mem_setOf_eq, spatialBoundaryPoint_normal, le_refl]⟩
    have hcontinuous : ContinuousAt (flux ∘ spatialBoundaryPoint normal) point :=
      hwithin.tendsto.comp hmaps
    exact ((continuous_apply normal).continuousAt.comp hcontinuous).continuousWithinAt
  apply face_eq_zero_of_test_annihilation normal hregion (fun point => flux point normal) htrace
  intro test htest
  obtain ⟨_hboundaryIntegrable, _hdefectIntegrable, hparts⟩ :=
    spatial_test_defect_eq_boundary_flux normal flux source test (htest.1.of_le (by simp))
      htest.2.1 (fun point hpoint hnonnegative => hflux point (htest.2.2 hpoint) hnonnegative)
      (fun point hpoint hpositive => hinterior point ⟨htest.2.2 hpoint, hpositive⟩)
  have hrestriction : (∫ point in {point : SpatialPoint | 0 < point normal},
      (∑ index, partialDerivative index test point * flux point index) -
        test point * source point) =
      ∫ point in upperRegion,
        (∑ index, partialDerivative index test point * flux point index) -
          test point * source point := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous).measurableSet inter_subset_right
    intro point hpoint
    have houtside : point ∉ tsupport test := by
      intro hsupport
      exact hpoint.2 ⟨htest.2.2 hsupport, hpoint.1⟩
    simp only [partialDerivative, fderiv_of_notMem_tsupport ℝ houtside,
      ContinuousLinearMap.zero_apply, zero_mul, Finset.sum_const_zero,
      image_eq_zero_of_notMem_tsupport houtside, sub_zero]
  rw [hrestriction, hweak test htest] at hparts
  linarith

theorem normal_derivative_eq_zero_of_local_metric_weak_equation
    (normal : SpatialIndex) {region : Set SpatialPoint} (hregion : IsOpen region)
    (metric : TensorField) (function source : SpatialPoint → ℝ)
    (hmetric : ∀ point ∈ region, 0 ≤ point normal →
      ContDiffWithinAt ℝ ∞ metric (closedUpperHalfSpace normal) point)
    (hfunction : ∀ point ∈ region, 0 ≤ point normal →
      ContDiffWithinAt ℝ 2 function (closedUpperHalfSpace normal) point)
    (hpositive : ∀ point ∈ region, 0 ≤ point normal → (metric point).PosDef)
    (hmixed : ∀ point ∈ region, point normal = 0 →
      ∀ index : SpatialIndex, index ≠ normal → (metric point)⁻¹ normal index = 0)
    (hsource : ContinuousOn source (region ∩ {point | 0 < point normal}))
    (hweak : ∀ test : SpatialPoint → ℝ, IsTest region test →
      (∫ point in region ∩ {point | 0 < point normal},
        (∑ index, partialDerivative index test point *
          laplacianFluxVectorWithin metric (closedUpperHalfSpace normal) function point index) -
          test point * source point) = 0) :
    ∀ point ∈ region, point normal = 0 →
      partialDerivativeWithin (closedUpperHalfSpace normal) normal function point = 0 := by
  classical
  have hflux : ∀ point ∈ region, 0 ≤ point normal →
      ContDiffWithinAt ℝ 1
        (laplacianFluxVectorWithin metric (closedUpperHalfSpace normal) function)
        {other | 0 ≤ other normal} point := by
    intro point hpoint hnonnegative
    exact laplacianFluxVectorWithin_contDiffWithinAt_one
      (hmetric point hpoint hnonnegative) (hfunction point hpoint hnonnegative)
      (uniqueDiffOn_closedUpperHalfSpace normal) hnonnegative
      (hpositive point hpoint hnonnegative).det_pos
  have hnormal := normal_flux_eq_zero_of_local_weak_equation normal hregion
    (laplacianFluxVectorWithin metric (closedUpperHalfSpace normal) function)
    source hflux hsource hweak
  intro point hpoint hzero
  have hnormalFlux := hnormal point hpoint hzero
  have hformula : laplacianFluxVectorWithin metric (closedUpperHalfSpace normal) function point normal =
      Real.sqrt (metric point).det * (metric point)⁻¹ normal normal *
        partialDerivativeWithin (closedUpperHalfSpace normal) normal function point := by
    unfold laplacianFluxVectorWithin
    rw [Finset.sum_eq_single normal]
    · simp only [weightedInverseMetric, Matrix.smul_apply, smul_eq_mul]
    · intro index _ hindex
      simp only [weightedInverseMetric, Matrix.smul_apply, smul_eq_mul,
        hmixed point hpoint hzero index hindex, mul_zero, zero_mul]
    · intro hnot
      exact (hnot (Finset.mem_univ normal)).elim
  rw [hformula] at hnormalFlux
  have hpos := hpositive point hpoint hzero.ge
  have hdensity : 0 < Real.sqrt (metric point).det := Real.sqrt_pos.mpr hpos.det_pos
  have hcoefficient : 0 < Real.sqrt (metric point).det * (metric point)⁻¹ normal normal :=
    mul_pos hdensity hpos.inv.diag_pos
  exact (mul_eq_zero.mp hnormalFlux).resolve_left hcoefficient.ne'

end JSPPenrose.HalfSpaceClassicalWeakForm
