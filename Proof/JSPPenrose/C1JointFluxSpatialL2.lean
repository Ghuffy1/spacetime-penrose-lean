module

public import JSPPenrose.UpperJointFluxDerivative

/-! Spatial Lipschitz control of the flux gives the required L2 spatial term. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.VectorWeakChain

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators ContDiff Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

theorem joint_flux_spatial_memLp_of_C1
    (region : Opens SpatialPoint) (scalar : SpatialPoint → ℝ)
    (hscalar : ContDiffOn ℝ 1 scalar region)
    (flux : SpatialPoint × SpatialPoint → SpatialPoint)
    (hflux : ContDiffOn ℝ 1 flux (region ×ˢ (univ : Set SpatialPoint)))
    (spatialLip : ℝ) (hspatialLip : 0 ≤ spatialLip)
    (hspatial : ∀ first ∈ region, ∀ second ∈ region, ∀ vector,
      ‖flux (first, vector) - flux (second, vector)‖ ≤
        spatialLip * ‖first - second‖ * ‖vector‖)
    (hgradient : MemLp (gradient scalar) 2 (volume.restrict region))
    (direction : SpatialIndex) :
    MemLp (jointFluxSpatial flux scalar direction) 2 (volume.restrict region) := by
  have hgradientContinuous : ContinuousOn (gradient scalar) region :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hscalar.continuousOn_fderiv_of_isOpen region.isOpen le_rfl)
  have hspatialContinuous : ContinuousOn (jointFluxSpatial flux scalar direction) region := by
    have hderivative := hflux.continuousOn_fderiv_of_isOpen (region.isOpen.prod isOpen_univ) le_rfl
    exact (hderivative.comp (continuousOn_id.prodMk hgradientContinuous)
      (fun point hpoint => ⟨hpoint, mem_univ _⟩)).clm_apply continuousOn_const
  apply hgradient.of_le_mul (c := spatialLip)
    (hspatialContinuous.aestronglyMeasurable region.isOpen.measurableSet)
  filter_upwards [ae_restrict_mem region.isOpen.measurableSet] with point hpoint
  have hfluxAt := (hflux.contDiffAt ((region.isOpen.prod isOpen_univ).mem_nhds
    (show (point, gradient scalar point) ∈ (region : Set SpatialPoint) ×ˢ univ from ⟨hpoint, mem_univ _⟩))).differentiableAt one_ne_zero
  have hpair : HasFDerivAt (fun other => (other, gradient scalar point))
      ((ContinuousLinearMap.id ℝ SpatialPoint).prod (0 : SpatialPoint →L[ℝ] SpatialPoint)) point :=
    (hasFDerivAt_id point).prodMk (hasFDerivAt_const (gradient scalar point) point)
  have hpartial := hfluxAt.hasFDerivAt.comp point hpair
  have hderivative : fderiv ℝ (fun other => flux (other, gradient scalar point)) point =
      (fderiv ℝ flux (point, gradient scalar point)).comp
        (ContinuousLinearMap.inl ℝ SpatialPoint SpatialPoint) := by
    have hinclusion : ((ContinuousLinearMap.id ℝ SpatialPoint).prod
        (0 : SpatialPoint →L[ℝ] SpatialPoint)) =
          ContinuousLinearMap.inl ℝ SpatialPoint SpatialPoint := by
      ext vector <;> rfl
    simpa only [hinclusion] using! hpartial.fderiv
  have hbound : ‖fderiv ℝ (fun other => flux (other, gradient scalar point)) point‖ ≤
      spatialLip * ‖gradient scalar point‖ := by
    apply norm_fderiv_le_of_lip' ℝ (mul_nonneg hspatialLip (norm_nonneg _))
    filter_upwards [region.isOpen.mem_nhds hpoint] with other hother
    calc
      _ ≤ spatialLip * ‖other - point‖ * ‖gradient scalar point‖ :=
        hspatial other hother point hpoint (gradient scalar point)
      _ = _ := by ring
  have hformula : jointFluxSpatial flux scalar direction point =
      fderiv ℝ (fun other => flux (other, gradient scalar point)) point (spatialDirection direction) := by
    rw [hderivative]
    rfl
  rw [hformula]
  calc
    _ ≤ ‖fderiv ℝ (fun other => flux (other, gradient scalar point)) point‖ *
        ‖spatialDirection direction‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (fun other => flux (other, gradient scalar point)) point‖ := by
      simp only [spatialDirection, PiLp.norm_single, norm_one, mul_one]
    _ ≤ _ := hbound

end

end JSPPenrose.VectorWeakChain
