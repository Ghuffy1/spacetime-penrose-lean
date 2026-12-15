module

public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import JSPPenrose.C1JointFluxWeakDerivative
public import Mathlib.Topology.Compactness.LocallyCompact

/-! Compactly supported tests localize the joint chain rule inside the
open upper region, without an extension across its boundary. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.VectorWeakChain

noncomputable section
set_option maxHeartbeats 1200000

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff Topology RealInnerProductSpace
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NonlinearEvans

theorem local_joint_flux_weak_derivative_L2
    (region : Opens SpatialPoint) (scalar : SpatialPoint → ℝ)
    (hscalar : ContDiffOn ℝ 1 scalar region)
    (hessian : SpatialIndex → SpatialIndex → L2D (region : Set SpatialPoint))
    (hweakHessian : ∀ direction, HasWeakGradOn (region : Set SpatialPoint)
      (partialD direction scalar) (fun index => hessian direction index))
    (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (hflux : ContDiffOn ℝ 1 flux (region ×ˢ (univ : Set SpatialPoint)))
    (hfluxMem : MemLp (fun point => flux (point, gradient scalar point)) 2 (volume.restrict region))
    (direction : SpatialIndex) (principalBound : ℝ)
    (hprincipalBound : ∀ point ∈ region, ‖jointFluxPrincipal flux scalar point‖ ≤ principalBound)
    (hspatialMem : MemLp (jointFluxSpatial flux scalar direction) 2 (volume.restrict region)) :
    ∃ values derivative : SpatialIndex → L2D (region : Set SpatialPoint),
      (∀ row, (values row : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
        fun point => flux (point, gradient scalar point) row) ∧
      (∀ row, HasWeakDerivOn (region : Set SpatialPoint) direction (values row) (derivative row)) ∧
      (∀ᵐ point ∂volume.restrict region, vectorOfClasses derivative point =
        jointFluxPrincipal flux scalar point
          (vectorOfClasses (fun index => hessian direction index) point) +
            jointFluxSpatial flux scalar direction point) := by
  have hgradientContinuous : ContinuousOn (gradient scalar) region :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hscalar.continuousOn_fderiv_of_isOpen region.isOpen le_rfl)
  have hprincipalContinuous : ContinuousOn (jointFluxPrincipal flux scalar) region := by
    have hderivative := hflux.continuousOn_fderiv_of_isOpen (region.isOpen.prod isOpen_univ) le_rfl
    exact (hderivative.comp (continuousOn_id.prodMk hgradientContinuous)
      (fun point hp => ⟨hp, mem_univ _⟩)).clm_comp continuousOn_const
  have hproduct : MemLp (fun point => jointFluxPrincipal flux scalar point
      (vectorOfClasses (fun index => hessian direction index) point)) 2 (volume.restrict region) := by
    apply (Lp.memLp (vectorOfClasses (fun index => hessian direction index))).of_le_mul
      (c := principalBound)
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hprincipalContinuous.aestronglyMeasurable region.isOpen.measurableSet).prodMk
          (Lp.memLp (vectorOfClasses (fun index => hessian direction index))).aestronglyMeasurable))
    filter_upwards [ae_restrict_mem region.isOpen.measurableSet] with point hp
    exact ((jointFluxPrincipal flux scalar point).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hprincipalBound point hp) (norm_nonneg _))
  let derivativeValue := fun point => jointFluxPrincipal flux scalar point
    (vectorOfClasses (fun index => hessian direction index) point) + jointFluxSpatial flux scalar direction point
  have hderivativeMem : MemLp derivativeValue 2 (volume.restrict region) := hproduct.add hspatialMem
  let values := fun row => (hfluxMem.eval_piLp row).toLp (fun point => flux (point, gradient scalar point) row)
  let derivative := fun row => (hderivativeMem.eval_piLp row).toLp (fun point => derivativeValue point row)
  have hvalues (row : SpatialIndex) : (values row : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      fun point => flux (point, gradient scalar point) row := (hfluxMem.eval_piLp row).coeFn_toLp
  have hderivative (row : SpatialIndex) : (derivative row : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      fun point => derivativeValue point row := (hderivativeMem.eval_piLp row).coeFn_toLp
  refine ⟨values, derivative, hvalues, ?_, ?_⟩
  · intro row test htest htestCompact htestSupport
    obtain ⟨compact, hcompact, hsupport, hcompactRegion⟩ :=
      exists_compact_between htestCompact region.isOpen htestSupport
    let smaller : Opens SpatialPoint := ⟨interior compact, isOpen_interior⟩
    have hsmaller : (smaller : Set SpatialPoint) ⊆ region := interior_subset.trans hcompactRegion
    let localHessian := fun first second =>
      ((Lp.memLp (hessian first second)).mono_measure
        (Measure.restrict_mono hsmaller le_rfl)).toLp (hessian first second)
    have hlocalHessian (first second : SpatialIndex) :
        (localHessian first second : SpatialPoint → ℝ) =ᵐ[volume.restrict smaller]
          hessian first second := MemLp.coeFn_toLp _
    have hlocalWeak (first : SpatialIndex) : HasWeakGradOn smaller
        (partialD first scalar) (fun second => localHessian first second) :=
      ((hweakHessian first).mono hsmaller).congr_ae EventuallyEq.rfl
        (fun second => (hlocalHessian first second).symm)
    let image := (fun point => (point, gradient scalar point)) '' compact
    have himage : IsCompact image := hcompact.image_of_continuousOn
      (continuousOn_id.prodMk (hgradientContinuous.mono hcompactRegion))
    have himageTarget : image ⊆ region ×ˢ (univ : Set SpatialPoint) := by
      rintro _ ⟨point, hp, rfl⟩
      exact ⟨hcompactRegion hp, mem_univ _⟩
    obtain ⟨localValues, localDerivative, hlocalValues, hlocalDerivative, hlocalFormula⟩ :=
      joint_flux_weak_derivative_L2 smaller scalar (hscalar.mono hsmaller) localHessian hlocalWeak
        ⟨region ×ˢ (univ : Set SpatialPoint), region.isOpen.prod isOpen_univ⟩ flux hflux
        image himage himageTarget
        (fun point hp => ⟨point, interior_subset hp, rfl⟩)
        (hfluxMem.mono_measure (Measure.restrict_mono hsmaller le_rfl)) direction principalBound
        (fun point hp => hprincipalBound point (hsmaller hp))
        (hspatialMem.mono_measure (Measure.restrict_mono hsmaller le_rfl))
    have hvalueAgreement : (localValues row : SpatialPoint → ℝ)
        =ᵐ[volume.restrict smaller] values row :=
      Filter.EventuallyEq.trans (hlocalValues row)
        (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hsmaller (hvalues row)))
    have hderivativeAgreement : (localDerivative row : SpatialPoint → ℝ)
        =ᵐ[volume.restrict smaller] derivative row := by
      filter_upwards [hlocalFormula, vectorOfClasses_ae localDerivative,
        vectorOfClasses_ae (fun index => localHessian direction index),
        ae_restrict_of_ae_restrict_of_subset hsmaller
          (vectorOfClasses_ae (fun index => hessian direction index)),
        ae_all_iff.mpr (fun index => hlocalHessian direction index),
        ae_restrict_of_ae_restrict_of_subset hsmaller (hderivative row)]
          with point hf hlv hlocalv hv he hd
      have hrowVector : vectorOfClasses (fun index => localHessian direction index) point =
          vectorOfClasses (fun index => hessian direction index) point := by
        rw [hlocalv, hv]
        ext index
        exact he index
      rw [hrowVector] at hf
      rw [hlv] at hf
      have hrow := congrArg (fun vector : SpatialPoint => vector row) hf
      have hequal : localDerivative row point = derivativeValue point row := by
        simpa only [PiLp.toLp_apply, derivativeValue] using hrow
      exact hequal.trans hd.symm
    have h := hlocalDerivative row test htest htestCompact hsupport
    have hleft : (∫ point in region, values row point * partialD direction test point) =
        ∫ point in smaller, localValues row point * partialD direction test point := by
      calc
        _ = ∫ point in smaller, values row point * partialD direction test point := by
          apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero region.isOpen.measurableSet hsmaller
          intro point hp
          have hnot : point ∉ tsupport test := fun hm => hp.2 (hsupport hm)
          simp only [partialD, fderiv_of_notMem_tsupport ℝ hnot, ContinuousLinearMap.zero_apply, mul_zero]
        _ = _ := integral_congr_ae (hvalueAgreement.symm.mono fun point hp => by dsimp only; rw [hp])
    have hright : (∫ point in region, derivative row point * test point) =
        ∫ point in smaller, localDerivative row point * test point := by
      calc
        _ = ∫ point in smaller, derivative row point * test point := by
          apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero region.isOpen.measurableSet hsmaller
          intro point hp
          rw [image_eq_zero_of_notMem_tsupport (fun hm => hp.2 (hsupport hm)), mul_zero]
        _ = _ := integral_congr_ae (hderivativeAgreement.symm.mono fun point hp => by dsimp only; rw [hp])
    rw [hleft, hright]
    exact h
  · filter_upwards [vectorOfClasses_ae derivative, ae_all_iff.mpr hderivative] with point hv hd
    rw [hv]
    ext row
    exact hd row

end

end JSPPenrose.VectorWeakChain
