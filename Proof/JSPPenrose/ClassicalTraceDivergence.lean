module

public import JSPPenrose.C1JointTraceCoefficients
import all JSPPenrose.C1CoupledClassicalEquation

/-! Conversion of the classical trace into its divergence form for a continuously differentiable prescribed field. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Matrix MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

set_option maxHeartbeats 2200000 in
theorem divergence_of_classical_coupled_trace
    (region : Opens SpatialPoint) (base tensor : TensorField)
    (height prescribed scalar : SpatialPoint → ℝ)
    (hbase : ContDiffOn ℝ ∞ base region) (htensor : ContDiffOn ℝ ∞ tensor region)
    (hprescribed : ContDiffOn ℝ 1 prescribed region)
    (hpositive : ∀ point ∈ region, (base point).PosDef)
    (hsymmetric : ∀ first second, (fun other => base other first second) =
      (fun other => base other second first))
    (hscalar : ContDiffOn ℝ 2 scalar region)
    (scale : ℝ) (hscale : 0 < scale) (viscosity capillarity : ℝ)
    (hheight : ∀ point ∈ region, heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base scalar scalar point) (height point) = prescribed point)
    (trace : ∀ point ∈ region,
      (∑ first, ∑ second, coordinateCoupledPrincipal base (profileLapse scale) height scalar point first second *
        (tensor point first second + coordinateFluxWeight base (profileLapse scale) height scalar point *
          coordinateHessian base scalar point first second)) +
      viscosity * (∑ first, ∑ second,
        (base point)⁻¹ first second * coordinateHessian base scalar point first second) =
          capillarity * scalar point) :
    let matrix := fun point => (base point)⁻¹
    let density := fun point => Real.sqrt (base point).det
    let flux := fun point => metricViscousProfileFlux scale hscale
      (fun other => positiveMatrixFrame (matrix other)) density prescribed viscosity point (gradient scalar point)
    let source := fun point => metricProfileSource scale hscale
      (fun other => positiveMatrixFrame (matrix other)) density prescribed
      (fun other => CoordinateInitialData.matrixForm (tensor other)) (gradient prescribed) point
        (gradient scalar point) - capillarity * density point * scalar point
    ContDiffOn ℝ 1 flux region ∧ ContinuousOn source region ∧
      ∀ point ∈ region, (∑ i, partialDerivative i (fun y => flux y i) point) = -source point := by
  intro matrix density flux source
  have hmatrix : ContDiffOn ℝ ∞ matrix region := fun point hp =>
    (contDiffAt_tensor_inverse ((hbase point hp).contDiffAt (region.isOpen.mem_nhds hp))
      (hpositive point hp).det_pos.ne').contDiffWithinAt
  have hdensity : ContDiffOn ℝ ∞ density region := by
    intro point hp
    have hentry (first second : SpatialIndex) :
        ContDiffAt ℝ ∞ (fun other => base other first second) point :=
      (tensorEntryMap first second).contDiff.contDiffAt.comp point
        ((hbase point hp).contDiffAt (region.isOpen.mem_nhds hp))
    exact ((contDiffAt_tensor_det hentry).sqrt (hpositive point hp).det_pos.ne').contDiffWithinAt
  have hmatrixPositive : ∀ point ∈ (region : Set SpatialPoint), (matrix point).PosDef :=
    fun point hp => (hpositive point hp).inv
  have hgradient : ContDiffOn ℝ 1 (gradient scalar) region := by
    intro point hp
    change ContDiffWithinAt ℝ 1
      (fun other => (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ scalar other)) region point
    exact ((InnerProductSpace.toDual ℝ SpatialPoint).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
      point (((hscalar point hp).contDiffAt (region.isOpen.mem_nhds hp)).fderiv_right
        (m := 1) (by norm_num))).contDiffWithinAt
  have hfluxJoint := metricViscousProfileFlux_contDiffOn_one scale hscale matrix density prescribed
    region region.isOpen hmatrix hdensity hprescribed hmatrixPositive viscosity
  have hflux : ContDiffOn ℝ 1 flux region :=
    hfluxJoint.comp (contDiffOn_id.prodMk hgradient)
      (fun point hp => ⟨hp, mem_univ _⟩)
  have hsource : ContinuousOn source region :=
    (metricProfileSource_gradient_comp_continuousOn scale hscale matrix tensor density prescribed
      region region.isOpen hmatrix htensor hdensity hprescribed hmatrixPositive scalar
      hgradient.continuousOn).sub ((continuousOn_const.mul hdensity.continuousOn).mul hscalar.continuousOn)
  refine ⟨hflux,hsource,?_⟩
  intro point hp
  have hnear := region.isOpen.mem_nhds hp
  have hpositiveNear : ∀ᶠ other in 𝓝 point, (base other).PosDef :=
    Filter.eventually_of_mem hnear (fun other hother => hpositive other hother)
  have hheightNear : ∀ᶠ other in 𝓝 point, heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base scalar scalar other) (height other) = prescribed other :=
    Filter.eventually_of_mem hnear (fun other hother => hheight other hother)
  have hdivergence := coordinate_viscous_flux_divergence_C1 base height prescribed scalar scale hscale viscosity
    ((hbase point hp).contDiffAt hnear) hpositiveNear hsymmetric
    ((hscalar point hp).contDiffAt hnear) ((hprescribed point hp).contDiffAt hnear) hheightNear
  have hsourceValue := frame_coordinate_source base tensor density height prescribed scalar
    (hpositive point hp) scale hscale (hheight point hp)
  change (∑ index, partialDerivative index (fun other => metricViscousProfileFlux scale hscale
    (fun location => positiveMatrixFrame ((base location)⁻¹)) density prescribed viscosity other
      (gradient scalar other) index) point) = -source point
  rw [hdivergence]
  dsimp only [source]
  rw [hsourceValue]
  have htrace :
      (∑ first, ∑ second, coordinateCoupledPrincipal base (profileLapse scale) height scalar point first second *
        (tensor point first second + coordinateFluxWeight base (profileLapse scale) height scalar point *
          coordinateHessian base scalar point first second)) =
      coordinateTensorTrace base tensor (profileLapse scale) height scalar point +
        coordinateFluxWeight base (profileLapse scale) height scalar point *
          (∑ first, ∑ second, coordinateCoupledPrincipal base (profileLapse scale) height scalar
            point first second * coordinateHessian base scalar point first second) := by
    simp only [coordinateTensorTrace, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    ring
  have ht := trace point hp
  rw [htrace] at ht
  unfold density
  linear_combination Real.sqrt (base point).det * ht

end
end JSPPenrose.CoupledWarp
