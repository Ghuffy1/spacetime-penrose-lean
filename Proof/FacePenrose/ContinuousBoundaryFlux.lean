module

public import FacePenrose.BoundaryStrip
public import JSPPenrose.InverseMetric

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.HalfSpaceClassicalWeakForm

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology
open NeumannReflection

private theorem integrableOn_upper_of_compact_cutoff
    (normal : SpatialIndex) {region support : Set SpatialPoint} (hregion : IsOpen region)
    (hsupport : IsCompact support) (hsub : support ⊆ region)
    {function : SpatialPoint → ℝ}
    (hcontinuous : ContinuousOn function (region ∩ {point | 0 ≤ point normal}))
    (hzero : ∀ point ∉ support, function point = 0) :
    IntegrableOn function (region ∩ {point | 0 < point normal}) volume := by
  have hclosed : IsClosed {point : SpatialPoint | 0 ≤ point normal} :=
    isClosed_le continuous_const (EuclideanSpace.proj normal).continuous
  have hcompact := hsupport.inter_right hclosed
  have hintegrable := (hcontinuous.mono (inter_subset_inter hsub Subset.rfl)).integrableOn_compact
    (μ := volume) hcompact
  exact hintegrable.of_forall_sdiff_eq_zero
    (hregion.inter (isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous)).measurableSet
    (fun point hpoint => hzero point fun hmem => by
      have hpositive : 0 < point normal := hpoint.1.2
      exact hpoint.2 ⟨hmem, show 0 ≤ point normal from hpositive.le⟩)

private theorem integral_normal_derivative_eq_neg_face_integral
    (normal : SpatialIndex) {region : Set SpatialPoint} {test : SpatialPoint → ℝ}
    (htest : IsTest region test) :
    Integrable (fun point : Fin 2 → ℝ => test (spatialBoundaryPoint normal point)) volume ∧
      (∫ point in region ∩ {point : SpatialPoint | 0 < point normal},
          partialDerivative normal test point) =
        -(∫ point : Fin 2 → ℝ, test (spatialBoundaryPoint normal point)) := by
  let axialFlux : SpatialPoint → CartesianPoint := fun _ => Pi.single normal 1
  have hsum (point : SpatialPoint) :
      (∑ index, partialDerivative index test point * axialFlux point index) -
          test point * (0 : ℝ) = partialDerivative normal test point := by
    simp [axialFlux, Pi.single_apply, mul_ite]
  obtain ⟨hface, _, hparts⟩ := spatial_test_defect_eq_boundary_flux normal axialFlux
    (fun _ => 0) test (htest.1.of_le (by simp)) htest.2.1
    (fun _ _ _ => contDiffWithinAt_const)
    (fun _ _ _ => by simp [spatialDivergence, axialFlux])
  simp only [hsum, axialFlux, Pi.single_eq_same, mul_one] at hface hparts
  have hrestrict : (∫ point in {point : SpatialPoint | 0 < point normal},
        partialDerivative normal test point) =
      ∫ point in region ∩ {point : SpatialPoint | 0 < point normal},
        partialDerivative normal test point := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous).measurableSet
      inter_subset_right ?_
    intro point hpoint
    have houtside : point ∉ tsupport test := fun h => hpoint.2 ⟨htest.2.2 h, hpoint.1⟩
    simp only [partialDerivative, fderiv_of_notMem_tsupport ℝ houtside,
      _root_.zero_apply]
  exact ⟨hface, hrestrict.symm.trans hparts⟩

private theorem strip_test_defect (normal : SpatialIndex) (n : ℕ)
    {cutoff : SpatialPoint → ℝ} (hcutoff : ContDiff ℝ ∞ cutoff)
    (flux : SpatialPoint → CartesianPoint) (source : SpatialPoint → ℝ) (point : SpatialPoint) :
    (∑ index, partialDerivative index (fun other => cutoff other * boundaryStrip normal n other)
        point * flux point index) - (cutoff point * boundaryStrip normal n point) * source point =
      boundaryStrip normal n point *
        ((∑ index, partialDerivative index cutoff point * flux point index) -
          cutoff point * source point) +
        (cutoff point * partialDerivative normal (boundaryStrip normal n) point) *
          flux point normal := by
  have hterm (index : SpatialIndex) :
      partialDerivative index (fun other => cutoff other * boundaryStrip normal n other)
          point * flux point index =
        boundaryStrip normal n point * (partialDerivative index cutoff point * flux point index) +
          (cutoff point * partialDerivative index (boundaryStrip normal n) point) *
            flux point index := by
    rw [partialDerivative_mul (hcutoff.differentiable (by simp) point)
      ((boundaryStrip_contDiff normal n).differentiable (by simp) point)]
    ring
  have hsingle :
      (∑ index, (cutoff point * partialDerivative index (boundaryStrip normal n) point) *
          flux point index) =
        (cutoff point * partialDerivative normal (boundaryStrip normal n) point) *
          flux point normal := by
    refine Finset.sum_eq_single normal (fun index _ hindex => ?_) (by simp)
    simp [partialDerivative_boundaryStrip, hindex]
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsingle]
  ring

private theorem normal_flux_nonpos_of_continuous_local_weak_equation
    (normal : SpatialIndex) {region : Set SpatialPoint} (hregion : IsOpen region)
    (flux : SpatialPoint → CartesianPoint) (source : SpatialPoint → ℝ)
    (hflux : ContinuousOn flux (region ∩ {point | 0 ≤ point normal}))
    (hsource : ContinuousOn source (region ∩ {point | 0 ≤ point normal}))
    (hweak : ∀ test : SpatialPoint → ℝ, IsTest region test →
      (∫ point in region ∩ {point | 0 < point normal},
        (∑ index, partialDerivative index test point * flux point index) -
          test point * source point) = 0)
    (point : SpatialPoint) (hpoint : point ∈ region) (hnormal : point normal = 0) :
    flux point normal ≤ 0 := by
  classical
  by_contra! hpos
  let closedRegion := region ∩ {point : SpatialPoint | 0 ≤ point normal}
  let upperRegion := region ∩ {point : SpatialPoint | 0 < point normal}
  let level := flux point normal / 2
  have hlevelPos : 0 < level := half_pos hpos
  have hlevelLt : level < flux point normal := half_lt_self hpos
  have hcomponent (index : SpatialIndex) :
      ContinuousOn (fun other => flux other index) closedRegion :=
    (continuous_apply index).comp_continuousOn hflux
  have hpositiveSet : {other : SpatialPoint | level < flux other normal} ∈
      𝓝[closedRegion] point :=
    (hcomponent normal point ⟨hpoint, hnormal.ge⟩).tendsto.eventually (eventually_gt_nhds hlevelLt)
  obtain ⟨neighborhood, hneighborhood, hlevel⟩ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpositiveSet
  obtain ⟨cutoff, hsupport, hcompact, hcutoff, hrange, hone⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (inter_mem hneighborhood (hregion.mem_nhds hpoint))
  have hsupportRegion : tsupport cutoff ⊆ region := hsupport.trans inter_subset_right
  have hcutoffNonneg (other : SpatialPoint) : 0 ≤ cutoff other :=
    (hrange (mem_range_self other)).1
  have hmeasurable : MeasurableSet upperRegion :=
    (hregion.inter (isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous)).measurableSet
  have hpartial {function : SpatialPoint → ℝ} (hfunction : ContDiff ℝ ∞ function)
      (index : SpatialIndex) : Continuous (partialDerivative index function) :=
    ((hfunction.of_le (show (1 : ℕ∞ω) ≤ ∞ from by simp)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const
  let residual := fun other =>
    (∑ index, partialDerivative index cutoff other * flux other index) - cutoff other * source other
  have hresidual : IntegrableOn residual upperRegion volume := by
    apply integrableOn_upper_of_compact_cutoff normal hregion hcompact hsupportRegion
    · exact (continuousOn_finsetSum _ fun index _ =>
        (hpartial hcutoff index).continuousOn.mul (hcomponent index)).sub
        (hcutoff.continuous.continuousOn.mul hsource)
    · intro other hout
      simp only [residual, partialDerivative, fderiv_of_notMem_tsupport ℝ hout,
        _root_.zero_apply, image_eq_zero_of_notMem_tsupport hout, zero_mul,
        Finset.sum_const_zero, sub_zero]
  have hcutoffDerivative : IntegrableOn (partialDerivative normal cutoff) upperRegion volume :=
    integrableOn_upper_of_compact_cutoff normal hregion hcompact hsupportRegion
      (hpartial hcutoff normal).continuousOn (fun other hout => by
        simp only [partialDerivative, fderiv_of_notMem_tsupport ℝ hout,
          _root_.zero_apply])
  let faceMass := ∫ facePoint : Fin 2 → ℝ, cutoff (spatialBoundaryPoint normal facePoint)
  have hfaceInt := (integral_normal_derivative_eq_neg_face_integral normal
    ⟨hcutoff, hcompact, hsupportRegion⟩).1
  have hface : Continuous (spatialBoundaryPoint normal) := by
    apply cartesianCoordinates.symm.continuous.comp
    exact Continuous.finInsertNth (A := fun _ : SpatialIndex => ℝ) normal
      (continuous_const : Continuous (fun _ : Fin 2 → ℝ => (0 : ℝ))) continuous_id
  let projection : Fin 2 → ℝ := fun index => point (normal.succAbove index)
  have hfaceProjection : spatialBoundaryPoint normal projection = point := by
    apply cartesianCoordinates.injective
    change Fin.insertNth (α := fun _ : SpatialIndex => ℝ) normal 0
      (fun index => point (normal.succAbove index)) = (fun index => point index)
    exact Fin.insertNth_eq_iff.mpr ⟨hnormal.symm, rfl⟩
  have hfaceMass : 0 < faceMass :=
    integral_pos_of_integrable_nonneg_ne_zero (hcutoff.continuous.comp hface) hfaceInt
      (fun other => hcutoffNonneg (spatialBoundaryPoint normal other)) (x := projection)
      (by norm_num [hfaceProjection, hone])
  let stripDerivative := fun n other =>
    cutoff other * partialDerivative normal (boundaryStrip normal n) other
  have hstrip (n : ℕ) : IntegrableOn (stripDerivative n) upperRegion volume :=
    integrableOn_upper_of_compact_cutoff normal hregion hcompact hsupportRegion
      (hcutoff.continuous.mul (hpartial (boundaryStrip_contDiff normal n) normal)).continuousOn
      (fun other hout => by simp only [stripDerivative,
        image_eq_zero_of_notMem_tsupport hout, zero_mul])
  have hweighted (n : ℕ) :
      IntegrableOn (fun other => stripDerivative n other * flux other normal) upperRegion volume :=
    integrableOn_upper_of_compact_cutoff normal hregion hcompact hsupportRegion
      ((hcutoff.continuous.mul (hpartial (boundaryStrip_contDiff normal n) normal)).continuousOn.mul
        (hcomponent normal))
      (fun other hout => by simp only [stripDerivative,
        image_eq_zero_of_notMem_tsupport hout, zero_mul])
  have hmassIdentity (n : ℕ) :
      (∫ other in upperRegion, stripDerivative n other) =
        -faceMass - ∫ other in upperRegion,
          boundaryStrip normal n other * partialDerivative normal cutoff other := by
    let test : SpatialPoint → ℝ := fun other => cutoff other * boundaryStrip normal n other
    have htest : IsTest region test :=
      ⟨hcutoff.mul (boundaryStrip_contDiff normal n), hcompact.mul_right,
        tsupport_mul_subset_left.trans hsupportRegion⟩
    have hparts := (integral_normal_derivative_eq_neg_face_integral normal htest).2
    have hproduct (other : SpatialPoint) : partialDerivative normal test other =
        boundaryStrip normal n other * partialDerivative normal cutoff other +
          stripDerivative n other := by
      rw [partialDerivative_mul (hcutoff.differentiable (by simp) other)
        ((boundaryStrip_contDiff normal n).differentiable (by simp) other)]
      rw [mul_comm (partialDerivative normal cutoff other)]
    have htrace (other : Fin 2 → ℝ) : test (spatialBoundaryPoint normal other) =
        cutoff (spatialBoundaryPoint normal other) := by
      simp only [test, boundaryStrip_eq_one (spatialBoundaryPoint_normal normal other), mul_one]
    simp only [hproduct, htrace] at hparts
    rw [integral_add (integrable_boundaryStrip_mul normal n hcutoffDerivative) (hstrip n)] at hparts
    change (∫ other in upperRegion, _) + (∫ other in upperRegion, _) = -faceMass at hparts
    linarith
  have hweakIdentity (n : ℕ) :
      (∫ other in upperRegion, boundaryStrip normal n other * residual other) +
        (∫ other in upperRegion, stripDerivative n other * flux other normal) = 0 := by
    let test : SpatialPoint → ℝ := fun other => cutoff other * boundaryStrip normal n other
    have htest : IsTest region test :=
      ⟨hcutoff.mul (boundaryStrip_contDiff normal n), hcompact.mul_right,
        tsupport_mul_subset_left.trans hsupportRegion⟩
    have hzero := hweak test htest
    change (∫ other in upperRegion, _) = 0 at hzero
    simp only [test, strip_test_defect normal n hcutoff flux source] at hzero
    exact (integral_add (integrable_boundaryStrip_mul normal n hresidual)
      (hweighted n)).symm.trans hzero
  have hcompare (n : ℕ) :
      (∫ other in upperRegion, stripDerivative n other * flux other normal) ≤
        level * (∫ other in upperRegion, stripDerivative n other) := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hweighted n) ((hstrip n).const_mul level) hmeasurable
    intro other hother
    rw [mul_comm (stripDerivative n other)]
    by_cases hs : other ∈ tsupport cutoff
    · have hpositive : 0 < other normal := hother.2
      exact mul_le_mul_of_nonpos_right
        (hlevel ⟨(hsupport hs).1, hother.1, show 0 ≤ other normal from hpositive.le⟩).le
        (mul_nonpos_of_nonneg_of_nonpos (hcutoffNonneg other)
          (partialDerivative_boundaryStrip_normal_nonpos normal n other))
    · simp only [stripDerivative, image_eq_zero_of_notMem_tsupport hs, zero_mul, mul_zero, le_refl]
  have hbound (n : ℕ) : 0 ≤
      (∫ other in upperRegion, boundaryStrip normal n other * residual other) +
        level * (-faceMass - ∫ other in upperRegion,
          boundaryStrip normal n other * partialDerivative normal cutoff other) := by
    rw [← hmassIdentity n, ← hweakIdentity n]
    exact add_le_add le_rfl (hcompare n)
  have hlimResidual := tendsto_integral_boundaryStrip_mul normal hmeasurable
    (fun _ h => h.2) hresidual
  have hlimCutoff := tendsto_integral_boundaryStrip_mul normal hmeasurable
    (fun _ h => h.2) hcutoffDerivative
  have hlimit := hlimResidual.add
    ((tendsto_const_nhds (x := level)).mul ((tendsto_const_nhds (x := -faceMass)).sub hlimCutoff))
  have hnonneg : 0 ≤ level * (-faceMass) := by
    simpa only [sub_zero, zero_add] using
      le_of_tendsto_of_tendsto tendsto_const_nhds hlimit (Eventually.of_forall hbound)
  exact (not_le_of_gt (mul_neg_of_pos_of_neg hlevelPos (neg_neg_of_pos hfaceMass))) hnonneg

/-- A continuous flux satisfying the weak equation against ambient tests has zero normal
component on the flat face. No derivative of the flux is needed at the face. -/
theorem normal_flux_eq_zero_of_continuous_local_weak_equation
    (normal : SpatialIndex) {region : Set SpatialPoint} (hregion : IsOpen region)
    (flux : SpatialPoint → CartesianPoint) (source : SpatialPoint → ℝ)
    (hflux : ContinuousOn flux (region ∩ {point | 0 ≤ point normal}))
    (hsource : ContinuousOn source (region ∩ {point | 0 ≤ point normal}))
    (hweak : ∀ test : SpatialPoint → ℝ, IsTest region test →
      (∫ point in region ∩ {point | 0 < point normal},
        (∑ index, partialDerivative index test point * flux point index) -
          test point * source point) = 0) :
    ∀ point ∈ region, point normal = 0 → flux point normal = 0 := by
  intro point hpoint hnormal
  have hnonpos := normal_flux_nonpos_of_continuous_local_weak_equation normal hregion
    flux source hflux hsource hweak point hpoint hnormal
  have hnonneg := normal_flux_nonpos_of_continuous_local_weak_equation normal hregion
    (fun point => -flux point) (fun point => -source point) hflux.neg hsource.neg
    (fun test htest => by
      have hneg (other : SpatialPoint) :
          (∑ index, partialDerivative index test other * (-flux other) index) -
              test other * (-source other) =
            -((∑ index, partialDerivative index test other * flux other index) -
              test other * source other) := by
        simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
        ring
      simp only [hneg, integral_neg, hweak test htest, neg_zero]) point hpoint hnormal
  exact le_antisymm hnonpos (neg_nonpos.mp hnonneg)

end JSPPenrose.HalfSpaceClassicalWeakForm
