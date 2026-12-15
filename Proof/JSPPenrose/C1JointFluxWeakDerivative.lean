module

public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import JSPPenrose.JointFluxLinearization
public import JSPPenrose.SmoothUpperL2Derivative

/-! The actual joint flux has L2 tangential derivatives from a C1 scalar
and its weak Hessian. The scalar source does not enter this chain rule. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.VectorWeakChain

noncomputable section
set_option maxHeartbeats 1200000

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff Topology RealInnerProductSpace
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NonlinearEvans

theorem joint_flux_weak_derivative_L2
    (region : Opens SpatialPoint) (scalar : SpatialPoint → ℝ)
    (hscalar : ContDiffOn ℝ 1 scalar region)
    (hessian : SpatialIndex → SpatialIndex → L2D (region : Set SpatialPoint))
    (hweakHessian : ∀ direction, HasWeakGradOn (region : Set SpatialPoint)
      (partialD direction scalar) (fun index => hessian direction index))
    (target : Opens (SpatialPoint × SpatialPoint))
    (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (hflux : ContDiffOn ℝ 1 flux target)
    (compact : Set (SpatialPoint × SpatialPoint)) (hcompact : IsCompact compact)
    (hcompactTarget : compact ⊆ target)
    (himage : ∀ point ∈ region, (point, gradient scalar point) ∈ compact)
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
  let rows (index : SpatialIndex) : SpatialPoint → SpatialPoint →L[ℝ] ℝ :=
    gradCLM (fun column => hessian index column)
  have hpartialContinuous (index : SpatialIndex) : ContinuousOn (partialD index scalar) region :=
    (hscalar.continuousOn_fderiv_of_isOpen region.isOpen le_rfl).clm_apply continuousOn_const
  have hrows (index : SpatialIndex) : HasWeakFDerivOn region
      (fun point => gradient scalar point index) (rows index) volume := by
    have h := (hasWeakGradOn_iff_hasWeakFDerivOn region.isOpen
      ((hpartialContinuous index).locallyIntegrableOn region.isOpen.measurableSet)
      (fun column => locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp (hessian index column)).locallyIntegrable (by norm_num)))).mp
          (hweakHessian index)
    simpa only [gradient_coordinate_apply, partialD, partialDerivative, rows] using! h
  have hfirst : HasWeakFDerivOn region scalar
      (gradCLM (fun index point => gradient scalar point index)) volume := by
    have hdual : gradCLM (fun index point => gradient scalar point index) = fderiv ℝ scalar := by
      funext point
      ext vector
      rw [gradCLM_apply]
      have hvector : (WithLp.toLp 2 (fun index => gradient scalar point index) : SpatialPoint) =
          gradient scalar point := by ext index; rfl
      rw [hvector]
      exact inner_gradient_left (f := scalar) (x := point) (y := vector)
    rw [hdual]
    exact hasWeakFDerivOn_fderiv hscalar
  have hsymmetry : ∀ᵐ point ∂volume.restrict region, ∀ row : SpatialIndex,
      rows row point (spatialDirection direction) = rows direction point (spatialDirection row) :=
    ae_all_iff.mpr fun row => weak_hessian_symmetry region scalar
      (fun index point => gradient scalar point index) rows hfirst hrows row direction
  let derivativeMap (row : SpatialIndex) (point : SpatialPoint) : SpatialPoint →L[ℝ] ℝ :=
    (fderiv ℝ (fun pair => flux pair row) (point, gradient scalar point)).comp
      ((ContinuousLinearMap.id ℝ SpatialPoint).prod
        (∑ index : SpatialIndex, (rows index point).smulRight (spatialDirection index)))
  have hcomponent (row : SpatialIndex) : HasWeakFDerivOn region
      (fun point => flux (point, gradient scalar point) row) (derivativeMap row) volume := by
    apply comp_of_compact_image (joint_gradient_hasWeakFDerivOn region scalar rows hrows)
      target (fun pair => flux pair row)
      ((EuclideanSpace.proj (𝕜 := ℝ) row).contDiff.comp_contDiffOn hflux)
      compact hcompact hcompactTarget himage
  have hsplit : (fun point => WithLp.toLp 2
      (fun row => derivativeMap row point (spatialDirection direction)))
      =ᵐ[volume.restrict region] fun point =>
        jointFluxPrincipal flux scalar point
          (vectorOfClasses (fun index => hessian direction index) point) +
            jointFluxSpatial flux scalar direction point := by
    filter_upwards [hsymmetry, vectorOfClasses_ae (fun index => hessian direction index),
      ae_restrict_mem region.isOpen.measurableSet] with point hs hv hp
    have hdifferentiable := (hflux.contDiffAt
      (target.isOpen.mem_nhds (hcompactTarget (himage point hp)))).differentiableAt one_ne_zero
    have hentry (row : SpatialIndex) :
        fderiv ℝ (fun pair => flux pair row) (point, gradient scalar point) =
          (EuclideanSpace.proj (𝕜 := ℝ) row).comp (fderiv ℝ flux (point, gradient scalar point)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) row).hasFDerivAt.comp _ hdifferentiable.hasFDerivAt).fderiv
    have hvector : (∑ index : SpatialIndex,
        (rows index point).smulRight (spatialDirection index)) (spatialDirection direction) =
        WithLp.toLp 2 (fun index => rows direction point (spatialDirection index)) := by
      ext index
      calc
        _ = rows index point (spatialDirection direction) := by
          simp [spatialDirection, EuclideanSpace.single, Pi.single_apply]
        _ = _ := hs index
    have hrowVector : (WithLp.toLp 2
        (fun index => rows direction point (spatialDirection index)) : SpatialPoint) =
        vectorOfClasses (fun index => hessian direction index) point := by
      rw [hv]
      ext index
      simp only [PiLp.toLp_apply, rows, spatialDirection, gradCLM_apply_single]
    ext row
    change derivativeMap row point (spatialDirection direction) = _
    unfold derivativeMap
    rw [ContinuousLinearMap.comp_apply, hentry,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, hvector, hrowVector]
    change (fderiv ℝ flux (point, gradient scalar point)
      (spatialDirection direction, vectorOfClasses (fun index => hessian direction index) point)) row = _
    have hpair : (spatialDirection direction, vectorOfClasses (fun index => hessian direction index) point) =
        (0, vectorOfClasses (fun index => hessian direction index) point) +
          (spatialDirection direction, 0) := by ext <;> simp
    change (fderiv ℝ flux (point, gradient scalar point)
      (spatialDirection direction, vectorOfClasses (fun index => hessian direction index) point)) row =
      (fderiv ℝ flux (point, gradient scalar point)
        (0, vectorOfClasses (fun index => hessian direction index) point) +
        fderiv ℝ flux (point, gradient scalar point) (spatialDirection direction, 0)) row
    exact congrArg (fun vector : SpatialPoint => vector row)
      ((congrArg (fderiv ℝ flux (point, gradient scalar point)) hpair).trans (map_add _ _ _))
  have hgradientContinuous : ContinuousOn (gradient scalar) region :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hscalar.continuousOn_fderiv_of_isOpen region.isOpen le_rfl)
  have hprincipalContinuous : ContinuousOn (jointFluxPrincipal flux scalar) region := by
    have hderivative := hflux.continuousOn_fderiv_of_isOpen target.isOpen le_rfl
    exact (hderivative.comp (continuousOn_id.prodMk hgradientContinuous)
      (fun point hp => hcompactTarget (himage point hp))).clm_comp continuousOn_const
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
      fun point => derivativeMap row point (spatialDirection direction) := by
    filter_upwards [(hderivativeMem.eval_piLp row).coeFn_toLp, hsplit] with point hd hs
    change derivative row point = _
    rw [hd]
    exact congrArg (fun vector : SpatialPoint => vector row) hs.symm
  refine ⟨values, derivative, hvalues, ?_, ?_⟩
  · intro row test htest htestCompact htestSupport
    have h := (hcomponent row (spatialDirection direction)).integral_eq htest htestCompact htestSupport
    have hleft : (∫ point in region, values row point * partialD direction test point) =
        ∫ point, flux (point, gradient scalar point) row * partialD direction test point := by
      calc
        _ = ∫ point in region, flux (point, gradient scalar point) row * partialD direction test point :=
          integral_congr_ae ((hvalues row).mono fun point hp => by rw [hp])
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hp => by
          simp only [partialD, fderiv_of_notMem_tsupport ℝ
            (fun hm => hp (htestSupport hm)), ContinuousLinearMap.zero_apply, mul_zero])
    have hright : (∫ point in region, derivative row point * test point) =
        ∫ point, derivativeMap row point (spatialDirection direction) * test point := by
      calc
        _ = ∫ point in region, derivativeMap row point (spatialDirection direction) * test point :=
          integral_congr_ae ((hderivative row).mono fun point hp => by rw [hp])
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun point hp => by
          rw [image_eq_zero_of_notMem_tsupport (fun hm => hp (htestSupport hm)), mul_zero])
    rw [hleft, hright]
    simpa only [smul_eq_mul, mul_comm, partialD, spatialDirection] using h
  · filter_upwards [vectorOfClasses_ae derivative,
      ae_all_iff.mpr (fun row => (hderivativeMem.eval_piLp row).coeFn_toLp)] with point hv hd
    rw [hv]
    ext row
    exact hd row

end

end JSPPenrose.VectorWeakChain
