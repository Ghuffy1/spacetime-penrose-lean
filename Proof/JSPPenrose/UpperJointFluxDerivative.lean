module

public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import JSPPenrose.SmoothUpperL2Derivative
public import JSPPenrose.JointFluxLinearization

/-! A smooth upper-side joint flux has the derivative determined by the same L2 Hessian. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.VectorWeakChain

noncomputable section
set_option maxHeartbeats 1200000

open Filter MeasureTheory Metric Set TopologicalSpace NonlinearEvans
open scoped BigOperators ContDiff Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

theorem joint_flux_partialD_eq
    (region : Opens SpatialPoint) (scalar : SpatialPoint → ℝ)
    (hscalar : ContDiffOn ℝ 2 scalar region)
    (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (hflux : ContDiffOn ℝ 1 flux (region ×ˢ (univ : Set SpatialPoint)))
    {point : SpatialPoint} (hpoint : point ∈ region) (direction row : SpatialIndex) :
    partialD direction (fun other => flux (other, gradient scalar other) row) point =
      (jointFluxPrincipal flux scalar point
        (WithLp.toLp 2 (fun index => partialD index (partialD direction scalar) point)) +
          jointFluxSpatial flux scalar direction point) row := by
  have hscalarAt := hscalar.contDiffAt (region.isOpen.mem_nhds hpoint)
  have hgradient : ContDiffAt ℝ 1 (gradient scalar) point := by
    change ContDiffAt ℝ 1
      (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ scalar other)) point
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      point (hscalarAt.fderiv_right (m := 1) (by norm_num))
  have hfluxAt := (hflux.contDiffAt ((region.isOpen.prod isOpen_univ).mem_nhds
    (show (point, gradient scalar point) ∈ (region : Set SpatialPoint) ×ˢ univ from ⟨hpoint, mem_univ _⟩))).differentiableAt one_ne_zero
  have hgradientDirection : fderiv ℝ (gradient scalar) point (spatialDirection direction) =
      WithLp.toLp 2 (fun index => partialD index (partialD direction scalar) point) := by
    ext index
    have hcomponent := ((EuclideanSpace.proj (𝕜 := ℝ) index).hasFDerivAt.comp point
      (hgradient.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    have hsymmetry : partialD direction (partialD index scalar) point =
        partialD index (partialD direction scalar) point := by
      change partialDerivative direction (partialDerivative index scalar) point =
        partialDerivative index (partialDerivative direction scalar) point
      rw [
        Elliptic.secondPartial_eq_fderiv_fderiv hscalarAt direction index,
        Elliptic.secondPartial_eq_fderiv_fderiv hscalarAt index direction]
      exact hscalarAt.isSymmSndFDerivAt (by norm_num) (spatialDirection direction) (spatialDirection index)
    have hcomponentFunction : (EuclideanSpace.proj (𝕜 := ℝ) index) ∘ gradient scalar = partialD index scalar := by
      funext other
      exact gradient_coordinate_apply scalar other index
    have hevaluate := congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ =>
      derivative (spatialDirection direction)) hcomponent
    rw [hcomponentFunction] at hevaluate
    exact hevaluate.symm.trans hsymmetry
  have hpair : HasFDerivAt (fun other => (other, gradient scalar other))
      ((ContinuousLinearMap.id ℝ SpatialPoint).prod (fderiv ℝ (gradient scalar) point)) point :=
    (hasFDerivAt_id point).prodMk (hgradient.differentiableAt one_ne_zero).hasFDerivAt
  have hcomposition := ((EuclideanSpace.proj (𝕜 := ℝ) row).hasFDerivAt.comp point
    (hfluxAt.hasFDerivAt.comp point hpair)).fderiv
  change fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) row) ∘ flux ∘ fun other => (other, gradient scalar other)) point
    (spatialDirection direction) = _
  rw [hcomposition]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, hgradientDirection]
  change (fderiv ℝ flux (point, gradient scalar point)
    (spatialDirection direction, WithLp.toLp 2
      (fun index => partialD index (partialD direction scalar) point))) row = _
  have hsplit : (spatialDirection direction, WithLp.toLp 2
      (fun index => partialD index (partialD direction scalar) point)) =
      (0, WithLp.toLp 2 (fun index => partialD index (partialD direction scalar) point)) +
        (spatialDirection direction, 0) := by ext <;> simp
  rw [hsplit, map_add]
  rfl

theorem upper_joint_flux_derivative_L2
    (region : Opens SpatialPoint) (scalar : SpatialPoint → ℝ)
    (hscalar : ContDiffOn ℝ 2 scalar region)
    (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (hflux : ContDiffOn ℝ 1 flux (region ×ˢ (univ : Set SpatialPoint)))
    (direction : SpatialIndex) (hessian : SpatialIndex → L2D (region : Set SpatialPoint))
    (hhessian : HasWeakGradOn (region : Set SpatialPoint) (partialD direction scalar) (fun i => hessian i))
    (principalBound : ℝ)
    (hprincipal : ∀ point ∈ region, ‖jointFluxPrincipal flux scalar point‖ ≤ principalBound)
    (hspatial : MemLp (jointFluxSpatial flux scalar direction) 2 (volume.restrict region)) :
    ∃ derivative : SpatialIndex → L2D (region : Set SpatialPoint),
      (∀ row, (derivative row : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
        partialD direction (fun other => flux (other, gradient scalar other) row)) ∧
      (∀ᵐ point ∂volume.restrict region,
        vectorOfClasses derivative point =
          jointFluxPrincipal flux scalar point (vectorOfClasses hessian point) +
            jointFluxSpatial flux scalar direction point) := by
  have hpartialC1 : ContDiffOn ℝ 1 (partialD direction scalar) region := by
    intro point hpoint
    exact (((hscalar.contDiffAt (region.isOpen.mem_nhds hpoint)).fderiv_right
      (m := 1) (by norm_num)).clm_apply contDiffAt_const).contDiffWithinAt
  have hclassical := weak_gradient_eq_classical_on_open region region.isOpen
    (partialD direction scalar) hpartialC1 (fun i => hessian i) hhessian
    (fun index => locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp (hessian index)).locallyIntegrable (by norm_num)))
  have hgradient : ContDiffOn ℝ 1 (gradient scalar) region := by
    intro point hpoint
    change ContDiffWithinAt ℝ 1
      (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ scalar other)) region point
    exact ((InnerProductSpace.toDual ℝ SpatialPoint).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      point ((hscalar.contDiffAt (region.isOpen.mem_nhds hpoint)).fderiv_right
        (m := 1) (by norm_num))).contDiffWithinAt
  have hprincipalContinuous : ContinuousOn (jointFluxPrincipal flux scalar) region := by
    have hderivative := hflux.continuousOn_fderiv_of_isOpen (region.isOpen.prod isOpen_univ) le_rfl
    exact (hderivative.comp (continuousOn_id.prodMk hgradient.continuousOn)
      (fun point hpoint => ⟨hpoint, mem_univ _⟩)).clm_comp continuousOn_const
  have hproduct : MemLp (fun point => jointFluxPrincipal flux scalar point
      (vectorOfClasses hessian point)) 2 (volume.restrict region) := by
    apply (Lp.memLp (vectorOfClasses hessian)).of_le_mul (c := principalBound)
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hprincipalContinuous.aestronglyMeasurable region.isOpen.measurableSet |>.prodMk
          (Lp.memLp (vectorOfClasses hessian)).aestronglyMeasurable))
    filter_upwards [ae_restrict_mem region.isOpen.measurableSet] with point hpoint
    exact ((jointFluxPrincipal flux scalar point).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hprincipal point hpoint) (norm_nonneg _))
  let derivativeVector := fun point => jointFluxPrincipal flux scalar point
    (vectorOfClasses hessian point) + jointFluxSpatial flux scalar direction point
  have hderivativeLp : MemLp derivativeVector 2 (volume.restrict region) := hproduct.add hspatial
  let derivative := fun row => (hderivativeLp.eval_piLp row).toLp (fun point => derivativeVector point row)
  have hderivativeAE (row : SpatialIndex) : (derivative row : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region] fun point => derivativeVector point row :=
    (hderivativeLp.eval_piLp row).coeFn_toLp
  refine ⟨derivative, ?_, ?_⟩
  · intro row
    filter_upwards [hderivativeAE row, vectorOfClasses_ae hessian, ae_all_iff.mpr hclassical,
      ae_restrict_mem region.isOpen.measurableSet] with point hderivativePoint hvector hclassicalPoint hpoint
    rw [hderivativePoint]
    have hvectorClassical : vectorOfClasses hessian point =
        WithLp.toLp 2 (fun index => partialD index (partialD direction scalar) point) := by
      rw [hvector]
      ext index
      exact hclassicalPoint index
    change (jointFluxPrincipal flux scalar point (vectorOfClasses hessian point) +
      jointFluxSpatial flux scalar direction point) row = _
    rw [hvectorClassical]
    exact (joint_flux_partialD_eq region scalar hscalar flux hflux hpoint direction row).symm
  · filter_upwards [vectorOfClasses_ae derivative, ae_all_iff.mpr hderivativeAE]
      with point hvector hrows
    rw [hvector]
    ext row
    exact hrows row

end

end JSPPenrose.VectorWeakChain
